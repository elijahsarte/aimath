"""Verify the largest-component targets for seventeen-hole cuts with light lines."""

import argparse
from collections import Counter
from contextlib import contextmanager
from ctypes import CFUNCTYPE, POINTER, c_int, c_uint64
from functools import cache
from itertools import combinations
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from fifteen_cut_exceptions import fringe_relay_budget, separated_light_lines
from finite_checks import LEMKE
from heavy_box_frontier import fragment_unions
from six_cut_checks import sites
from square_cut_search import heavy_lines, image, remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, COLUMNS, ROWS
from ten_cut_accelerated import build_checker
from verify_python import Cache, HERE, SOURCES
from wide_cut_frontier import exact_escape, relay_closures, relay_cover


DELETIONS = 17
REPORT = CFUNCTYPE(None, c_uint64, c_uint64)


@contextmanager
def heavy_box_checker():
    with TemporaryDirectory(prefix="aimath-seventeen-heavy-box-") as directory:
        path = Path(directory) / ("heavy-box.dll" if platform == "nt" else "heavy-box.so")
        library = build_checker(path, "heavy_frontier_acceleration.c")
        library.box_parts.argtypes = (c_uint64, c_uint64, c_int, c_int, c_int,
                                      POINTER(c_uint64), REPORT)
        library.box_parts.restype = None
        library.outside_bound.argtypes = (c_uint64, c_uint64, POINTER(c_uint64), c_int)
        library.outside_bound.restype = c_int
        try:
            yield library
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)


def heavy_box_catalog(library, adjacency, action):
    covered_boxes = set()
    found = {}

    @REPORT
    def accept(part, border):
        found[part] = border

    columns = heavy_lines(COLUMNS, DELETIONS)
    for rows, row_slack in heavy_lines(ROWS, DELETIONS):
        for cols, col_slack in columns:
            box = rows & cols
            if box == ALL_SITES or box in covered_boxes:
                continue
            covered_boxes.update(image(box, p) for p in action)
            library.box_parts(rows, cols, row_slack, col_slack, DELETIONS, adjacency, accept)
    catalog = {}
    for part, border in found.items():
        if part not in catalog:
            catalog.update((image(part, p), image(border, p)) for p in action)
    return catalog


def individual_budgets(region, main, neighbors):
    depth = 0
    frontier = reached = main
    costs = {}
    while region:
        depth += 1
        upcoming = 0
        for v in sites(frontier):
            upcoming |= neighbors[v]
        frontier = upcoming & ~reached
        if not frontier:
            raise ValueError("The square has no escape path")
        reached |= frontier
        for v in sites(region & frontier):
            costs[v] = (1 << depth) - 2
        region &= ~frontier
    return costs


def matching_budgets(detached, main, neighbors):
    costs = individual_budgets(sum(detached), main, neighbors)

    @cache
    def visit(part):
        if not part:
            return 0
        v = part & -part
        rest = part ^ v
        budget = costs[v] + visit(rest)
        for u in sites(neighbors[v] & rest):
            near = (costs[u] == 2) + (costs[v] == 2)
            if near:
                # An occupied edge can retain at most two excess with two
                # near ends, or four excess with one near end.
                paired = 2 if near == 2 else 4
                budget = min(budget, paired + visit(rest ^ u))
        return budget

    return tuple(visit(part) for part in detached)


def escape_certificate(detached, cut, main, neighbors):
    budgets = matching_budgets(detached, main, neighbors)
    if sum(budgets) <= DELETIONS:
        return "matching", 0
    limits = tuple(fringe_relay_budget(part, cut, main, neighbors) for part in detached)
    if sum(m if limit is None else min(m, limit) for m, limit in zip(budgets, limits, strict=True)) <= DELETIONS:
        return "relay blocks", 0
    return "exact profiles", exact_escape(sum(detached), cut, neighbors, DELETIONS + 1)


def boundary_of(region, neighbors):
    adjacent = 0
    for v in sites(region):
        adjacent |= neighbors[v]
    return adjacent & ~region


def check_connected_light():
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    adjacency = (c_uint64 * 64)(*(neighbors[1 << v] for v in range(64)))
    counts = Counter()
    regions = largest_fringe = profiles = 0
    start = monotonic()
    with heavy_box_checker() as library:
        catalog = heavy_box_catalog(library, adjacency, action)
        if len(catalog) != 86458:
            raise ValueError("Unexpected heavy-box component census")
        print(f"Generated {len(catalog)} component masks in {monotonic() - start:.2f}s.", flush=True)
        for region, border in fragment_unions(catalog, action, DELETIONS):
            regions += 1
            largest_fringe = max(largest_fringe, region.bit_count())
            if largest_fringe >= (64 - DELETIONS + 1) // 2:
                raise ValueError(("The component containing a light line need not be largest", region))
            seen = set()
            for partial in relay_closures(region, border, neighbors, DELETIONS):
                counts["closures"] += 1
                cover = relay_cover(region, border, partial, neighbors)
                if cover is not None and 2 * cover <= DELETIONS:
                    counts["direct relays"] += 1
                    continue
                free = tuple(sites(ALL_SITES & ~(region | partial)))
                for extra in combinations(free, DELETIONS - partial.bit_count()):
                    cut = partial | sum(extra)
                    if cut in seen:
                        continue
                    seen.add(cut)
                    native = library.outside_bound(region, cut, adjacency, DELETIONS + 1)
                    if native < 0:
                        counts["different fringe"] += 1
                    elif native:
                        counts["individual costs"] += 1
                    else:
                        *detached, main = remaining_components(neighbors, cut)
                        if sum(detached) != region:
                            raise ValueError("The native and Python fringe checkers disagreed")
                        route, checked = escape_certificate(detached, cut, main, neighbors)
                        counts[route] += 1
                        profiles += checked
            if regions % 5000 == 0:
                print(f"Checked {regions} region orbits and {counts['closures']} closures "
                      f"in {monotonic() - start:.2f}s.", flush=True)
    return {"catalog": len(catalog), "regions": regions, "outside_size": largest_fringe,
            "routes": dict(counts), "profiles": profiles}


def check_separated_light():
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    cuts = separated_light_lines(neighbors, action, DELETIONS)
    total = len(cuts)
    counts = Counter()
    profiles = 0
    for cut in sorted(cuts):
        if cut not in cuts:
            continue
        orbit = {image(cut, p) for p in action}
        if not orbit <= cuts:
            raise ValueError("The cut set is missing a member of an orbit")
        cuts.difference_update(orbit)
        *detached, main = remaining_components(neighbors, cut)
        region = sum(detached)
        cover = relay_cover(region, boundary_of(region, neighbors), cut, neighbors)
        if cover is not None and 2 * cover <= DELETIONS:
            counts["direct relays"] += 1
        else:
            route, checked = escape_certificate(detached, cut, main, neighbors)
            counts[route] += 1
            profiles += checked
    return {"cuts": total, "orbits": sum(counts.values()), "routes": dict(counts), "profiles": profiles}


def verify_seventeen_largest(style):
    start = monotonic()
    names = ("heavy_frontier_acceleration.c", "heavy_box_frontier.py", "fifteen_cut_exceptions.py",
             "finite_checks.py", "six_cut_checks.py", "square_cut_search.py", "support_checks.py",
             "ten_cut_acceleration.c", "ten_cut_accelerated.py", "ten_cut_checks.py",
             "wide_cut_frontier.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["seventeen-hole verifier"] = Path(__file__).resolve()
    files["Lean stock escape audit"] = SOURCES / "ForestStocks.lean"

    def valid(value):
        if style == "connected":
            routes = value["routes"]
            tail = sum(routes.get(key, 0) for key in ("matching", "relay blocks", "exact profiles"))
            return value["catalog"] == 86458 and value["outside_size"] == 18 and tail == 73147
        return value["cuts"] == 704160 and value["orbits"] == 56546

    result = Cache().verify("certificate", f"pebbling/square/seventeen-hole/{style}/large",
                            {"edges": LEMKE[0], "deletions": DELETIONS},
                            check_connected_light if style == "connected" else check_separated_light,
                            validate=valid, files=files, assumptions=[], complete=True,
                            configuration={"light lines": style},)
    print(f"Verified largest-component targets with {style} light lines {result} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("style", choices=("connected", "separated"))
    verify_seventeen_largest(parser.parse_args().style)
