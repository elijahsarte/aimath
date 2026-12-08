"""Check every target at support 46 and detached targets at support 45.

Every factor line has at least two holes. The target is kept when counting holes.
"""

import argparse
from collections import Counter
from ctypes import POINTER, c_int, c_uint, c_uint64
from itertools import combinations_with_replacement
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from finite_checks import LEMKE
from heavy_box_frontier import fragment_unions
from nine_cut_checks import component_representatives
from six_cut_checks import sites
from square_cut_search import image, square_geometry, square_symmetries
from support_checks import COLUMNS, ROWS
from ten_cut_accelerated import build_checker
from verify_python import Cache, HERE, SOURCES
from wide_cut_frontier import relay_closures, relay_cover


DELETIONS = 17
EXPECTED = {"catalog": [[1, 25], [2, 4], [3, 4], [4, 1]], "region_orbits": 24,
            "closures": 41, "component_orbits": 12, "cut_witnesses": 71231565}
EXPECTED_EIGHTEEN = [39, 1917761890]


def quota_patterns(deletions):
    return tuple(tuple(2 + extra.count(i) for i in range(8))
                 for extra in combinations_with_replacement(range(8), deletions - 16))


def quota_orbits(action, patterns):
    seen = set()
    for rows in patterns:
        for columns in patterns:
            extras = tuple((line, q) for line, q in zip(ROWS + COLUMNS, rows + columns, strict=True) if q > 2)
            key = tuple(sorted(extras))
            if key in seen:
                continue
            seen.update(tuple(sorted((image(line, p), q) for line, q in extras)) for p in action)
            yield rows, columns


def near_balanced_components(neighbors, action, deletions=DELETIONS):
    # The proof in RESEARCH.md puts every detached component within the four
    # low-coordinate lines, plus the intersections of the exceptional lines.
    low_rows = ROWS[0] | ROWS[1]
    low_columns = COLUMNS[0] | COLUMNS[1]
    found = {}
    for rows, columns in quota_orbits(action, quota_patterns(deletions)):
        exceptional_rows = sum(line for line, q in zip(ROWS, rows, strict=True) if q > 2)
        exceptional_columns = sum(line for line, q in zip(COLUMNS, columns, strict=True) if q > 2)
        box = low_rows | low_columns | (exceptional_rows & exceptional_columns)
        limits = tuple(zip(ROWS + COLUMNS, rows + columns, strict=True))
        arms = (low_rows & ~(low_columns | exceptional_columns),
                low_columns & ~(low_rows | exceptional_rows))
        capacities = (rows[2] + rows[6], columns[2] + columns[6])

        def visit(part, adjacent, available):
            while True:
                if any((part & arm).bit_count() > cap for arm, cap in zip(arms, capacities, strict=True)):
                    return
                border = adjacent & ~part
                fixed_holes = border & ~available
                saturated = 0
                for line, quota in limits:
                    holes = (fixed_holes & line).bit_count()
                    if holes > quota or (part & line).bit_count() > 8 - quota:
                        return
                    if holes == quota:
                        saturated |= line
                forced = border & available & saturated
                if not forced:
                    break
                part |= forced
                available ^= forced
                for site in sites(forced):
                    adjacent |= neighbors[site]

            if all((border & line).bit_count() <= quota for line, quota in limits):
                if part not in found:
                    for permutation in action:
                        found[image(part, permutation)] = image(border, permutation)

            frontier = border & available
            while frontier:
                site = frontier & -frontier
                frontier ^= site
                available ^= site
                visit(part | site, adjacent | neighbors[site], available)

        available = box
        for site in sites(box):
            available ^= site
            visit(site, neighbors[site], available)
    return found


def respects_quotas(holes, lines):
    counts = tuple((holes & line).bit_count() for line in lines)
    return max(counts) <= 3 and counts.count(3) <= 1


def main_targets(catalog, neighbors, action):
    region_orbits = closures = 0
    for region, border in fragment_unions(catalog, action, DELETIONS):
        if not respects_quotas(border, ROWS) or not respects_quotas(border, COLUMNS):
            continue
        region_orbits += 1
        for partial in relay_closures(region, border, neighbors, DELETIONS):
            if not respects_quotas(partial, ROWS) or not respects_quotas(partial, COLUMNS):
                continue
            cover = relay_cover(region, border, partial, neighbors)
            if cover is None or cover > 8:
                raise ValueError(("No shallow relay cover", region, partial, cover))
            closures += 1
    return region_orbits, closures


def packed_quota(quota):
    return sum(q << (4 * i) for i, q in enumerate(quota))


def detached_targets(catalog, neighbors, action, deletions=DELETIONS):
    adjacency = (c_uint64 * 64)(*(neighbors[1 << v] for v in range(64)))
    patterns = quota_patterns(deletions)
    orbits = checked = 0
    with TemporaryDirectory(prefix="aimath-balanced-cuts-") as directory:
        path = Path(directory) / ("balanced.dll" if platform == "nt" else "balanced.so")
        library = build_checker(path, "near_balanced_acceleration.c")
        library.balanced_cuts.argtypes = (c_uint64, c_uint64, c_uint, c_uint,
                                          POINTER(c_uint64), POINTER(c_uint64))
        library.balanced_cuts.restype = c_int
        try:
            for component, border in component_representatives(catalog, action):
                stabilizer = tuple(p for p in action if image(component, p) == component)
                result = (c_uint64 * 2)()
                for rows, columns in quota_orbits(stabilizer, patterns):
                    if not library.balanced_cuts(component, border, packed_quota(rows),
                                                 packed_quota(columns), adjacency, result):
                        raise ValueError(("No detached target route", component, result[1]))
                print(f"Checked detached component {component:#x} in {result[0]} cuts.", flush=True)
                orbits += 1
                checked += result[0]
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    return orbits, checked


def verify_near_balanced():
    start = monotonic()
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)

    def compute():
        catalog = near_balanced_components(neighbors, action)
        shape_counts = Counter(part.bit_count() for part in catalog)
        region_orbits, closures = main_targets(catalog, neighbors, action)
        component_orbits, cuts = detached_targets(catalog, neighbors, action)
        return {"catalog": [list(item) for item in sorted(shape_counts.items())],
                "region_orbits": region_orbits, "closures": closures,
                "component_orbits": component_orbits, "cut_witnesses": cuts}

    dependencies = ("near_balanced_acceleration.c", "heavy_box_frontier.py", "wide_cut_frontier.py",
                    "twelve_cut_acceleration.c", "ten_cut_acceleration.c", "ten_cut_accelerated.py",
                    "ten_cut_checks.py", "support_checks.py", "six_cut_checks.py", "square_cut_search.py",
                    "nine_cut_checks.py", "finite_checks.py", "lean-toolchain")
    files = {name: HERE / name for name in dependencies}
    files["balanced seventeen-hole checker"] = Path(__file__).resolve()
    files["Lean factor cut audit"] = SOURCES / "LemkeFiberConnectivity.lean"
    result = Cache().verify("certificate", "pebbling/square/near-balanced/seventeen",
                            {"edges": LEMKE[0], "deletions": DELETIONS}, compute,
                            validate=lambda value: value == EXPECTED, files=files, assumptions=[],
                            configuration={"all lines have at least two holes": True}, complete=True)
    if result != EXPECTED:
        raise ValueError(("Unexpected near-balanced cut census", result))
    print(f"Verified the near-balanced support-46 cases {result} in {monotonic() - start:.2f}s.", flush=True)
    return result


def verify_eighteen_detached():
    start = monotonic()
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)

    def compute():
        catalog = near_balanced_components(neighbors, action, 18)
        return list(detached_targets(catalog, neighbors, action, 18))

    names = ("near_balanced_acceleration.c", "twelve_cut_acceleration.c", "ten_cut_acceleration.c",
             "ten_cut_accelerated.py", "support_checks.py", "six_cut_checks.py", "square_cut_search.py",
             "nine_cut_checks.py", "finite_checks.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["balanced detached-target checker"] = Path(__file__).resolve()
    files["Lean factor cut audit"] = SOURCES / "LemkeFiberConnectivity.lean"
    files["largest-component certificate"] = HERE / "balanced_core_cnf.py"
    result = Cache().verify("certificate", "pebbling/square/near-balanced/eighteen/detached",
                            {"edges": LEMKE[0], "deletions": 18}, compute,
                            validate=lambda value: value == EXPECTED_EIGHTEEN, files=files,
                            assumptions=[], configuration={"all lines have at least two holes": True},
                            complete=True)
    if result != EXPECTED_EIGHTEEN:
        raise ValueError(("Unexpected eighteen-hole detached census", result))
    print(f"Verified detached targets at support 45 {result} in {monotonic() - start:.2f}s.", flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detached-eighteen", action="store_true")
    args = parser.parse_args()
    if args.detached_eighteen:
        verify_eighteen_detached()
    else:
        verify_near_balanced()
