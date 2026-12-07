"""Check escapes to the large component using unions of relay obstructions."""

from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE
from six_cut_checks import sites
from square_cut_search import heavy_lines, image, remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, COLUMNS, ROWS
from ten_cut_checks import fragment_sets, terminal_solver
from verify_python import Cache, HERE


def detached_catalog(factor, neighbors, cut_size):
    """Generate component candidates in one heavy box from each symmetry orbit."""
    if not 1 <= cut_size <= 13:
        raise ValueError("Light row and column intersections need to stay connected")
    transformations = square_symmetries(factor)
    visited_boxes = set()
    found = {}
    columns = heavy_lines(COLUMNS, cut_size)
    for row_box, outside_rows in heavy_lines(ROWS, cut_size):
        for column_box, outside_columns in columns:
            box = row_box & column_box
            if box in visited_boxes:
                continue
            visited_boxes.update(image(box, p) for p in transformations)
            eligible = sum(v for v in sites(box)
                           if (neighbors[v] & ~row_box).bit_count() <= outside_rows
                           and (neighbors[v] & ~column_box).bit_count() <= outside_columns)
            pending = [(v, neighbors[v]) for v in sites(eligible)]
            seen = set()
            while pending:
                part, adjacent = pending.pop()
                if part in seen:
                    continue
                seen.add(part)
                if ((adjacent & ~row_box).bit_count() > outside_rows
                        or (adjacent & ~column_box).bit_count() > outside_columns
                        or (adjacent & ~box).bit_count() > cut_size):
                    continue
                boundary = adjacent & ~part
                if boundary.bit_count() <= cut_size:
                    found[part] = boundary
                pending.extend((part | v, adjacent | neighbors[v]) for v in sites(boundary & eligible)
                               if part | v not in seen)
    covered = {}
    for part, boundary in found.items():
        if part not in covered:
            covered.update((image(part, p), image(boundary, p)) for p in transformations)
    return covered


def relay_closures(region, boundary, neighbors, size):
    """Generate feasible unions of the hole sets needed to disable relays."""
    masks = {neighbors[z] & ~region for z in sites(boundary)}
    unions = {boundary}
    for mask in masks:
        unions.update(united for partial in tuple(unions) if (united := partial | mask).bit_count() <= size)
    return unions


def relay_cover(region, boundary, holes, neighbors):
    """Minimum number of available relays that cover all detached sites."""
    cover = {neighbors[z] & region for z in sites(boundary) if neighbors[z] & ~(holes | region)}
    seen = {0: 0}
    for patch in cover:
        for part, cost in tuple(seen.items()):
            larger = part | patch
            seen[larger] = min(seen.get(larger, len(cover) + 1), cost + 1)
    return seen.get(region)


def bounded_excess(total, caps):
    if not caps:
        if not total:
            yield ()
        return
    for first in range(max(0, total - sum(caps[1:])), min(caps[0], total) + 1):
        for rest in bounded_excess(total - first, caps[1:]):
            yield (first, *rest)


def exact_escape(region, holes, neighbors, excess):
    *fringe, largest = remaining_components(neighbors, holes)
    if sum(fringe) != region:
        return 0
    donors = tuple(sites(region))

    @cache
    def distance(v):
        front = seen = v
        depth = 0
        while not front & largest:
            following = 0
            for u in sites(front):
                following |= neighbors[u] & ~seen
            if not following:
                raise ValueError("Disconnected square")
            front = following
            seen |= following
            depth += 1
        return depth

    # A single full stack can always pay for its shortest path into the main component.
    caps = tuple((1 << distance(v)) - 2 for v in donors)
    if sum(caps) < excess:
        return 0
    solve = terminal_solver(largest, ALL_SITES, neighbors, 1)
    cases = 0
    for profile in bounded_excess(excess, caps):
        stock = dict(zip(donors, (c + 1 for c in profile), strict=True))
        if not solve(stock):
            raise ValueError(("Detached stock has no verified escape", holes, stock))
        cases += 1
    return cases


def check_large_targets(size):
    factor, neighbors = square_geometry()
    boundaries = detached_catalog(factor, neighbors, size)
    action = square_symmetries(factor)
    covered = set()
    exact = set()
    shapes = Counter()
    largest_cover = 0
    closures = 0
    for _, region, boundary in fragment_sets(boundaries, size):
        if region in covered:
            continue
        covered.update(image(region, p) for p in action)
        shapes[region.bit_count()] += 1
        for holes in relay_closures(region, boundary, neighbors, size):
            closures += 1
            cost = relay_cover(region, boundary, holes, neighbors)
            if cost is not None and 2 * cost < size + 1:
                largest_cover = max(largest_cover, cost)
                continue
            # A concrete cut disables precisely the relays in one closure.
            # Adding the unused holes covers every concrete cut with this closure.
            free = tuple(sites(ALL_SITES ^ (holes | region)))
            exact.update((region, holes | sum(extra))
                         for extra in combinations(free, size - holes.bit_count()))
    profiles = sum(exact_escape(region, holes, neighbors, size + 1) for region, holes in sorted(exact))
    return {"catalog": len(boundaries), "shapes": sorted([n, cnt] for n, cnt in shapes.items()),
            "closures": closures, "max_cover": largest_cover, "exact_cuts": len(exact), "profiles": profiles}


def verify_large_targets(size):
    start = monotonic()
    inputs = {name: HERE / name for name in ("finite_checks.py", "square_cut_search.py", "six_cut_checks.py",
                                              "support_checks.py", "ten_cut_checks.py")}
    inputs["large-component escape checker"] = Path(__file__).resolve()
    result = Cache().verify("checker", f"pebbling/square/large-component/{size}", {"edges": LEMKE[0]},
                            lambda: check_large_targets(size),
                            validate=lambda r: r["closures"] > 0 and 2 * r["max_cover"] < size + 1,
                            files=inputs, configuration={"deletions": size}, assumptions=[], complete=True)
    print(f"Large-component targets with {size} deletions verified {result} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return result


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=range(10, 14))
    verify_large_targets(parser.parse_args().size)
