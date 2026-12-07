"""Enumerate components confined to the heavy rows and columns of the original square."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE
from six_cut_checks import sites
from square_cut_search import heavy_lines, image, square_geometry, square_symmetries
from support_checks import ALL_SITES, COLUMNS, ROWS, flood
from verify_python import Cache, HERE
from wide_cut_frontier import exact_escape, relay_closures, relay_cover


def check_light_line_connectors(factor):
    """Every pair of factor vertices has a third vertex in no separating pair."""
    order = len(factor)
    all_sites = (1 << order) - 1
    neighbors = {1 << v: sum(1 << u for u in row) for v, row in enumerate(factor)}
    for a, b in combinations(neighbors, 2):
        other = all_sites ^ (a | b)
        used_by_separator = 0
        for u, v in combinations(sites(other), 2):
            if not flood(a, all_sites ^ (u | v), neighbors) & b:
                used_by_separator |= u | v
        if not other & ~used_by_separator:
            raise ValueError(("All auxiliary vertices belong to two-site separators", a, b))


def fits_lines(part, holes, fibers, budget):
    """Count required holes on disjoint lines, including still unassigned holes."""
    required = 0
    for line, heavy in fibers:
        deleted = (holes & line).bit_count()
        if heavy:
            if (part & line).bit_count() > 6:
                return False
            required += max(2, deleted)
        elif deleted > 1:
            return False
        else:
            required += deleted
    return required <= budget


def saturated_lines(holes, fibers, budget):
    """A new hole in one of these lines would exceed the deletion budget."""
    filled = []
    required = 0
    for line, heavy in fibers:
        chosen = (holes & line).bit_count()
        least = 2 if heavy else 0
        required += max(least, chosen)
        if chosen >= least:
            filled.append((line, not heavy and chosen == 1))
    return sum(line for line, full in filled if full or required == budget)


def two_hole_line_components(factor, neighbors):
    """Include the components outside the connected fibers when every line has two holes."""
    masks = {1 << v: sum(1 << u for u in row) for v, row in enumerate(factor)}
    star = sum(1 << v for v in (3, 4, 5, 7))
    fringe = (1 << 0) | (1 << 1)
    bad = set()
    for u, v in combinations(masks, 2):
        surviving = 255 ^ (u | v)
        anchor = star & surviving
        joined = flood(anchor & -anchor, surviving, masks)
        if joined != surviving:
            bad.add(u | v)
            if (surviving ^ joined) & ~fringe:
                raise ValueError("A two-site separator leaves a larger factor component")
    if bad != {0x05, 0x42, 0x44} or star & ~masks[1 << 6]:
        raise ValueError("The factor two-separator geometry changed")
    vertices = tuple(sites(ROWS[0] | ROWS[1]))
    for count in range(1, 9):
        for members in combinations(vertices, count):
            part = sum(members)
            if sum(bool(part & line) for line in COLUMNS) > 4 or flood(members[0], part, neighbors) != part:
                continue
            boundary = 0
            for v in members:
                boundary |= neighbors[v] & ~part
            if boundary.bit_count() <= 16 and all((boundary & line).bit_count() <= 2 for line in ROWS + COLUMNS):
                yield part, boundary


def tight_detached_catalog(factor, neighbors, size):
    if not 1 <= size <= 16:
        raise ValueError("The heavy-box census supports at most sixteen deletions")
    if size == 14:
        check_light_line_connectors(factor)
    action = square_symmetries(factor)
    boxes = set()
    found = {}
    columns = heavy_lines(COLUMNS, size)
    for row_box, row_slack in heavy_lines(ROWS, size):
        row_fibers = tuple((line, bool(row_box & line)) for line in ROWS)
        for column_box, column_slack in columns:
            box = row_box & column_box
            if box == ALL_SITES or box in boxes:
                continue
            boxes.update(image(box, p) for p in action)
            column_fibers = tuple((line, bool(column_box & line)) for line in COLUMNS)
            eligible = sum(v for v in sites(box)
                           if (neighbors[v] & ~row_box).bit_count() <= row_slack
                           and (neighbors[v] & ~column_box).bit_count() <= column_slack)

            def feasible(part, holes):
                return (holes.bit_count() <= size and fits_lines(part, holes, row_fibers, size)
                        and fits_lines(part, holes, column_fibers, size))

            def visit(part, adjacent, available):
                while True:
                    boundary = adjacent & ~part
                    # Each skipped vertex stays outside every extension of this prefix.
                    holes = boundary & ~available
                    if not feasible(part, holes):
                        return
                    saturated = saturated_lines(holes, row_fibers, size) | saturated_lines(holes, column_fibers, size)
                    forced = boundary & available & saturated
                    if not forced:
                        break
                    for v in sites(forced):
                        adjacent |= neighbors[v]
                    part |= forced
                    available ^= forced
                if feasible(part, boundary):
                    found[part] = boundary
                frontier = boundary & available
                while frontier:
                    v = frontier & -frontier
                    frontier ^= v
                    available ^= v
                    visit(part | v, adjacent | neighbors[v], available)
                    if not feasible(part, boundary & ~available):
                        break

            available = eligible
            for v in sites(eligible):
                available ^= v
                visit(v, neighbors[v], available)

    covered = {}
    for part, boundary in found.items():
        if part not in covered:
            covered.update((image(part, p), image(boundary, p)) for p in action)
    if size == 16:
        for part, boundary in two_hole_line_components(factor, neighbors):
            if part not in covered:
                covered.update((image(part, p), image(boundary, p)) for p in action)
    return covered


def at_least(planes, threshold, candidates):
    """Select component indices whose binary overlap counts meet the threshold."""
    larger = 0
    equal = candidates
    for i, bits in reversed(tuple(enumerate(planes))):
        if threshold & (1 << i):
            equal &= bits
        else:
            larger |= equal & bits
            equal &= ~bits
    return equal | larger


def fragment_unions(catalog, action, size):
    parts = tuple(catalog.items())
    part_sites = {v: 0 for v in sites(ALL_SITES)}
    boundary_sites = part_sites.copy()
    by_size = {}
    for i, (part, boundary) in enumerate(parts):
        index = 1 << i
        for v in sites(part):
            part_sites[v] |= index
        for v in sites(boundary):
            boundary_sites[v] |= index
        perimeter = boundary.bit_count()
        by_size[perimeter] = by_size.get(perimeter, 0) | index
    all_indices = (1 << len(parts)) - 1
    reached = set()
    pending = []

    def enqueue(part, boundary):
        if part not in reached:
            reached.update(image(part, p) for p in action)
            pending.append((part, boundary))

    for part, boundary in parts:
        enqueue(part, boundary)
    while pending:
        part, boundary = pending.pop()
        yield part, boundary
        excluded = 0
        for v in sites(part):
            excluded |= part_sites[v] | boundary_sites[v]
        for v in sites(boundary):
            excluded |= part_sites[v]
        available = all_indices & ~excluded
        overlap = [0] * size.bit_length()
        for v in sites(boundary):
            carry = available & boundary_sites[v]
            for i, bits in enumerate(overlap):
                overlap[i] ^= carry
                carry &= bits
                if not carry:
                    break
        reached_by_size = 0
        for perimeter, indices in by_size.items():
            required = perimeter + boundary.bit_count() - size
            candidates = available & indices
            reached_by_size |= at_least(overlap, required, candidates) if required > 0 else candidates
        for index in sites(reached_by_size):
            other, border = parts[index.bit_length() - 1]
            enqueue(part | other, boundary | border)


def check_heavy_box_large_targets(size):
    factor, neighbors = square_geometry()
    catalog = tight_detached_catalog(factor, neighbors, size)
    action = square_symmetries(factor)
    unresolved = set()
    shapes = Counter()
    largest_cover = closures = 0
    for region, boundary in fragment_unions(catalog, action, size):
        shapes[region.bit_count()] += 1
        for holes in relay_closures(region, boundary, neighbors, size):
            closures += 1
            count = relay_cover(region, boundary, holes, neighbors)
            if count is not None and 2 * count <= size:
                largest_cover = max(largest_cover, count)
                continue
            free = tuple(sites(ALL_SITES ^ (holes | region)))
            unresolved.update((region, holes | sum(extra))
                              for extra in combinations(free, size - holes.bit_count()))
    profiles = sum(exact_escape(region, holes, neighbors, size + 1)
                   for region, holes in sorted(unresolved))
    return {"catalog": len(catalog), "shapes": sorted([size, n] for size, n in shapes.items()),
            "closures": closures, "max_cover": largest_cover, "exact_cuts": len(unresolved), "profiles": profiles}


def verify_heavy_box_large_targets(size):
    if size not in (14, 15, 16):
        raise ValueError("Select fourteen, fifteen or sixteen deletions")
    start = monotonic()
    names = ("finite_checks.py", "square_cut_search.py", "six_cut_checks.py", "support_checks.py",
             "ten_cut_checks.py", "wide_cut_frontier.py")
    files = {name: HERE / name for name in names}
    files["heavy-box frontier"] = Path(__file__).resolve()
    result = Cache().verify(
        "checker", f"pebbling/square/heavy-box-large-component/{size}", {"edges": LEMKE[0]},
        lambda: check_heavy_box_large_targets(size),
        validate=lambda row: row["catalog"] > 0 and row["closures"] > 0 and 2 * row["max_cover"] <= size,
        files=files, configuration={"deletions": size}, assumptions=[], complete=True,
    )
    print(f"Large-component targets with {size} deletions and connected light lines verified {result} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return result


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(14, 15, 16))
    verify_heavy_box_large_targets(parser.parse_args().size)
