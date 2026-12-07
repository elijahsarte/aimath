"""Exact separator coverage using rows and columns with at most one deletion."""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE, adjacency
from six_cut_checks import biconnected, sites
from support_checks import ALL_SITES, COLUMNS, ROWS, SITES, flood
from verify_python import Cache, HERE, SOURCES


EIGHT_SHAPES = ((1, 55), (1, 1, 54), (2, 54), (3, 53), (4, 52))


def square_geometry():
    factor = adjacency(8, ((u - 1, v - 1) for u, v in LEMKE[0]))
    base_neighbors = {1 << i: sum(1 << j for j in row) for i, row in enumerate(factor)}
    for vertex in base_neighbors:
        remaining = 255 ^ vertex
        if flood(remaining & -remaining, remaining, base_neighbors) != remaining:
            raise ValueError("A factor layer may disconnect after one deletion")
    neighbors = {SITES[8 * i + j]: sum(SITES[8 * x + j] for x in factor[i])
                 + sum(SITES[8 * i + y] for y in factor[j])
                 for i in range(8) for j in range(8)}
    return factor, neighbors


def square_symmetries(factor):
    automorphisms = [
        p for p in permutations(range(8))
        if all(len(factor[u]) == len(factor[p[u]]) for u in range(8))
        and all(p[v] in factor[p[u]] for u in range(8) for v in factor[u])
    ]
    return tuple(transform for a in automorphisms for b in automorphisms
                 for transform in (tuple(SITES[8 * a[i] + b[j]] for i in range(8) for j in range(8)),
                                   tuple(SITES[8 * b[j] + a[i]] for i in range(8) for j in range(8))))


def image(mask, permutation):
    return sum(permutation[v.bit_length() - 1] for v in sites(mask))


def heavy_lines(fibers, size):
    return [(sum(lines), size - 2 * n)
            for n in range(1, size // 2 + 1) for lines in combinations(fibers, n)]


def off_core_components(neighbors, size):
    """Grow each possible detached component inside its heavy-line box."""
    if not 1 <= size <= 10:
        raise ValueError("Need at least three light rows and three light columns")
    boundaries = {}
    visited = 0
    columns = heavy_lines(COLUMNS, size)
    for row_box, row_space in heavy_lines(ROWS, size):
        for column_box, column_space in columns:
            box = row_box & column_box
            allowed = tuple(v for v in sites(box)
                            if (neighbors[v] & ~row_box).bit_count() <= row_space
                            and (neighbors[v] & ~column_box).bit_count() <= column_space)
            feasible = sum(allowed)
            pending = [(site, neighbors[site]) for site in allowed]
            seen = set()
            while pending:
                component, neighborhood = pending.pop()
                if component in seen:
                    continue
                seen.add(component)
                # These neighbors cannot join the component in this box.
                if ((neighborhood & ~row_box).bit_count() > row_space
                        or (neighborhood & ~column_box).bit_count() > column_space
                        or (neighborhood & ~box).bit_count() > size):
                    continue
                boundary = neighborhood & ~component
                if boundary.bit_count() <= size:
                    boundaries[component] = boundary
                for vertex in sites(boundary & feasible):
                    larger = component | vertex
                    if larger not in seen:
                        pending.append((larger, neighborhood | neighbors[vertex]))
            visited += len(seen)
    return boundaries, visited


def representative_cuts(boundaries, symmetries, size):
    """Normalize one detached component, then the surplus deletions in its stabilizer."""
    covered_components = set()
    cuts = set()
    representatives = 0
    for component, boundary in sorted(boundaries.items()):
        if component in covered_components:
            continue
        representatives += 1
        stabilizer = []
        for symmetry in symmetries:
            moved = image(component, symmetry)
            if boundaries.get(moved) != image(boundary, symmetry):
                raise ValueError("Boundary census is inconsistent with a square symmetry")
            covered_components.add(moved)
            if moved == component:
                stabilizer.append(symmetry)
        allowed = ALL_SITES ^ (component | boundary)
        extras = {sum(additions) for additions in
                  combinations(sites(allowed), size - boundary.bit_count())}
        while extras:
            chosen = extras.pop()
            extras.difference_update(image(chosen, symmetry) for symmetry in stabilizer)
            cuts.add(boundary | chosen)
    return sorted(cuts), representatives


def remaining_components(neighbors, cut):
    survivors = ALL_SITES ^ cut
    components = []
    while survivors:
        component = flood(survivors & -survivors, survivors, neighbors)
        survivors ^= component
        components.append(component)
    return sorted(components, key=int.bit_count)


def usable_relays(neighbors, cut, component, large):
    relays = set()
    for v in sites(component):
        choices = {z for z in sites(neighbors[v] & cut) if neighbors[z] & large}
        if not choices:
            raise ValueError(("Detached vertex lacks a two-edge route", cut, v))
        relays.update(choices)
    return sorted(relays)


def omission_count(neighbors, large, relays):
    if any(biconnected(large | relay, neighbors) for relay in relays):
        return 0
    for vertex in sites(large):
        core = large ^ vertex
        if neighbors[vertex] & core and any(biconnected(core | relay, neighbors) for relay in relays):
            return 1
    raise ValueError("No two-connected relay after at most one omission")


def check_eight():
    factor, neighbors = square_geometry()
    boundaries, visited = off_core_components(neighbors, 8)
    cuts, representatives = representative_cuts(boundaries, square_symmetries(factor), 8)
    shapes = Counter()
    omissions = 0
    for cut in cuts:
        *small, large = remaining_components(neighbors, cut)
        shape = tuple(c.bit_count() for c in (*small, large))
        if shape not in EIGHT_SHAPES:
            raise ValueError(("Unexpected eight-cut shape", cut, shape))
        shapes[shape] += 1
        if len(small) == 2 and not (neighbors[small[0]] & neighbors[small[1]] & cut):
            raise ValueError(("The two isolated vertices have no common removed neighbor", cut))
        for component in small:
            relays = usable_relays(neighbors, cut, component, large)
            omissions += omission_count(neighbors, large, relays)
    return {"shape_counts": tuple(shapes[shape] for shape in EIGHT_SHAPES), "cuts": len(cuts),
            "component_orbits": representatives, "components": len(boundaries), "visited": visited,
            "omissions": omissions}


def validate_eight(result):
    counts = result["shape_counts"]
    if (len(counts) != len(EIGHT_SHAPES) or sum(counts) != result["cuts"]
            or any(count < 0 for count in counts) or result["cuts"] == 0):
        raise ValueError("Incorrect separator counts")
    if not 0 < result["component_orbits"] <= result["components"] <= result["visited"]:
        raise ValueError("Incorrect connected-component coverage")
    if not 0 <= result["omissions"] <= result["cuts"] + counts[1]:
        raise ValueError("Incorrect relay coverage")
    return True


def verify_square_eight():
    start = monotonic()
    cache = Cache()
    dependencies = {"light-fiber separator search": Path(__file__).resolve(),
                    "root routing": SOURCES / "Support.lean",
                    "factor graph and moves": HERE / "finite_checks.py",
                    "component detection": HERE / "support_checks.py",
                    "cut vertex detection": HERE / "six_cut_checks.py"}
    result = cache.verify("checker", "pebbling/original-lemke-square-eight-cuts",
                          {"edges": LEMKE[0], "deletions": 8}, check_eight,
                          validate=validate_eight, files=dependencies, assumptions=[],
                          configuration={"light line omissions": 1}, complete=True)
    print(f"Eight-cut witnesses {result['shape_counts']}, with {result['omissions']} "
          f"one-vertex omissions. Covered {result['component_orbits']} component orbits "
          f"in {monotonic() - start:.2f}s.")
    return result


if __name__ == "__main__":
    verify_square_eight()
