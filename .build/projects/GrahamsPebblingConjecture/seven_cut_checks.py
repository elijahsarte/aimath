"""Exact size-seven cut certificates for the original Lemke square."""

import time
from collections import Counter
from itertools import combinations
from pathlib import Path

from finite_checks import LEMKE, adjacency, compositions, solver
from six_cut_checks import biconnected, sites
from support_checks import ALL_SITES, COLUMNS, ROWS, SITES, covered_neighborhoods, flood
from verify_python import Cache, HERE, SOURCES


CUT_SIZE = 7
SHAPES = ((1, 56), (2, 55), (1, 1, 55), (3, 54))


def eligible_boxes(factor, fibers):
    eligible = {mask for touched, mask in enumerate(covered_neighborhoods(factor, fibers))
                if touched.bit_count() <= CUT_SIZE and mask}
    return sorted(mask for mask in eligible
                  if not any(mask != other and mask & other == mask for other in eligible))


def off_core_boundaries(factor, neighbors):
    boundaries = {}
    visited = 0
    columns = eligible_boxes(factor, COLUMNS)
    for rows in eligible_boxes(factor, ROWS):
        for cols in columns:
            box = rows & cols
            pending = [(site, neighbors[site]) for site in sites(box)]
            seen = set()
            while pending:
                component, neighborhood = pending.pop()
                if component in seen:
                    continue
                seen.add(component)
                # These outside-box neighbors stay in the boundary of any
                # extension inside this box and would all need to be deleted.
                if (neighborhood & ~box).bit_count() > CUT_SIZE:
                    continue
                boundary = neighborhood & ~component
                if boundary.bit_count() <= CUT_SIZE:
                    boundaries[component] = boundary
                for vertex in sites(boundary & box):
                    larger = component | vertex
                    if larger not in seen:
                        pending.append((larger, neighborhood | neighbors[vertex]))
            visited += len(seen)
    return boundaries, visited


def product_certificate(edges):
    factor = adjacency(8, ((x - 1, y - 1) for x, y in edges))
    base = {1 << i: sum(1 << j for j in row) for i, row in enumerate(factor)}
    if flood(1, 255, base) != 255:
        raise ValueError("The factor is disconnected")
    neighbors = {SITES[8 * i + j]: sum(SITES[8 * x + j] for x in factor[i])
                 + sum(SITES[8 * i + y] for y in factor[j])
                 for i in range(8) for j in range(8)}
    boundaries, visited = off_core_boundaries(factor, neighbors)
    cuts = set()
    for component, boundary in boundaries.items():
        allowed = ALL_SITES ^ (component | boundary)
        for extra in combinations(sites(allowed), CUT_SIZE - boundary.bit_count()):
            cuts.add(boundary | sum(extra))
    shapes = Counter()
    entries = 0
    routes = 0
    for cut in sorted(cuts):
        left = ALL_SITES ^ cut
        components = []
        while left:
            connected = flood(left & -left, left, neighbors)
            left ^= connected
            components.append(connected)
        *small, core = sorted(components, key=int.bit_count)
        shape = tuple(c.bit_count() for c in (*small, core))
        if shape not in SHAPES:
            raise ValueError(("Unexpected component sizes", cut, shape))
        shapes[shape] += 1
        if len(small) == 2 and not (neighbors[small[0]] & neighbors[small[1]] & cut):
            raise ValueError(("No common neighbor for isolated vertices", cut))
        for component in small:
            relays = set()
            for v in sites(component):
                usable = {z for z in sites(neighbors[v] & cut) if neighbors[z] & core}
                if not usable:
                    raise ValueError(("No route from a detached vertex into the largest component", cut, v))
                relays.update(usable)
                routes += 1
            if not any(biconnected(core | z, neighbors) for z in sorted(relays)):
                raise ValueError(("No two-connected relay", cut, component))
            entries += 1
    return {"cut_count": len(cuts), "cut_shapes": tuple(shapes[s] for s in SHAPES),
            "component_boundaries": len(boundaries), "connected_search_states": visited,
            "entries": entries, "routes": routes}


def verify_original_square_seven():
    start = time.monotonic()
    cache = Cache()
    options = {
        "files": {"bounded connected-set search": Path(__file__).resolve(),
                  "small-cut primitives": HERE / "six_cut_checks.py",
                  "intact-fiber primitives": HERE / "support_checks.py",
                  "exact path cases and graph edges": HERE / "finite_checks.py",
                  "formal routing": SOURCES / "Support.lean"},
        "complete": True, "assumptions": [], "configuration": {"cut size": CUT_SIZE},
    }

    def compute():
        path = adjacency(3, [(0, 1), (1, 2)])
        for r in range(3):
            reaches = solver(path, r, 1)
            if any(not reaches(c) for c in compositions(4, 3)):
                raise ValueError("A detached three-vertex component needs four pebbles")
        return product_certificate(LEMKE[0])

    def validate(result):
        counts = result["cut_shapes"]
        if len(counts) != len(SHAPES) or any(count < 0 for count in counts):
            raise ValueError("Invalid original square cut counts")
        if sum(counts) != result["cut_count"] or not 0 < result["cut_count"]:
            raise ValueError("Incomplete original square cut coverage")
        if counts[0] + counts[1] + 2 * counts[2] + counts[3] != result["entries"]:
            raise ValueError("Incomplete relay coverage")
        routes = sum(count * sum(shape[:-1]) for count, shape in zip(counts, SHAPES, strict=True))
        if routes != result["routes"]:
            raise ValueError("Incomplete detached-vertex route coverage")
        if not 0 < result["component_boundaries"] <= result["connected_search_states"]:
            raise ValueError("Invalid connected search totals")
        return True

    result = cache.verify("checker", "pebbling/original-lemke-square-seven-cuts",
                          LEMKE[0], compute, validate=validate, **options)
    print(f"Original Lemke square size-seven separator counts {result['cut_shapes']}. "
          f"Checked {result['entries']} relays and {result['routes']} detached-vertex routes "
          f"in {time.monotonic() - start:.2f}s.")
    return result


if __name__ == "__main__":
    verify_original_square_seven()
