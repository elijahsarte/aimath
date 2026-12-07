"""Check detached targets in 64-pebble placements with twelve empty sites."""

import argparse
from ctypes import CFUNCTYPE, POINTER, c_int, c_uint64
from os import name as platform
from pathlib import Path
import tempfile
from time import monotonic

from finite_checks import LEMKE, compositions
from nine_cut_checks import component_representatives, equal_line_predecessors, transpose_mask
from six_cut_checks import sites
from square_cut_search import remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES
from ten_cut_accelerated import build_checker
from ten_cut_checks import biconnected_from, forest_bound, into_core_forest, largest_relay_block, terminal_solver
from verify_python import Cache, HERE
from wide_cut_frontier import detached_catalog, verify_large_targets


DELETIONS = 12
EXCESS = DELETIONS + 1
CANDIDATE = CFUNCTYPE(c_int, c_uint64)


def check_outside(core, target, occupied, forest, neighbors, required=3):
    outside = tuple(sites(occupied & ~core))
    by_target = terminal_solver(target, ALL_SITES ^ core, neighbors, 1)
    checked = 0
    for inside in range(required):
        by_core = terminal_solver(core, ALL_SITES ^ target, neighbors, required - inside)
        for extra in compositions(EXCESS - inside, len(outside)):
            stock = dict(zip(outside, (n + 1 for n in extra), strict=True))
            incoming = stock.copy()
            surplus = inside
            for v, parent in reversed(tuple(forest.items())):
                sent = incoming.get(v, 0) // 2
                if parent & core:
                    surplus += sent
                elif sent:
                    incoming[parent] = incoming.get(parent, 0) + sent
            if surplus >= required:
                continue
            checked += 1
            if not (by_target(stock) or by_core(stock)):
                raise ValueError(("Outside excess requires another route", target, core, stock, inside))
    return checked


def three_connected(core, neighbors):
    if core.bit_count() < 4 or any((neighbors[v] & core).bit_count() < 3 for v in sites(core)):
        return False
    for v in sites(core):
        following = core ^ v
        if not biconnected_from(following & -following, following, neighbors):
            return False
    return True


def verify_cut(target, cut, neighbors):
    *other, main = remaining_components(neighbors, cut)
    if target not in other:
        raise ValueError(("Target is not a detached component", target, cut))
    allowed = ALL_SITES ^ target
    occupied = allowed & ~cut
    relays = 0
    for v in sites(target):
        relays |= neighbors[v] & cut
    best = None
    for relay in sites(relays):
        block = largest_relay_block(relay, occupied | relay, neighbors)
        if block.bit_count() < 3 or not block & main:
            continue
        core = block ^ relay
        forest = into_core_forest(core, occupied, allowed, neighbors)
        if forest is None:
            continue
        bound = forest_bound(forest, core, occupied)
        if bound < EXCESS:
            return 0
        if best is None or bound < best[0]:
            best = bound, core, forest
    if best is not None:
        _, core, forest = best
        return check_outside(core, target, occupied, forest, neighbors)
    if any(neighbors[z] & main for z in sites(relays)) and three_connected(main, neighbors):
        # Three packets can reach an occupied endpoint in the main component
        # from any stock with at least five excess. Its fourth pebble is the
        # reserved baseline, so four can cross the deleted site.
        if main == occupied:
            return 0
        forest = into_core_forest(main, occupied, allowed, neighbors)
        if forest is not None:
            return check_outside(main, target, occupied, forest, neighbors, required=5)
    raise ValueError(("No relay core for a detached target", target, cut))


def scan_component(library, factor, neighbors, adjacency, component, boundary):
    def order(mask, border):
        return (c_int * 8)(*(-1 if p is None else p for p in equal_line_predecessors(factor, mask, border)))

    failures = []
    exact = profiles = 0

    @CANDIDATE
    def verify(cut):
        nonlocal exact, profiles
        try:
            checked = verify_cut(component, cut, neighbors)
        except Exception as problem:
            failures.append(problem)
            return 0
        profiles += checked
        exact += checked > 0
        return 1

    @CANDIDATE
    def sample(cut):
        try:
            verify_cut(component, cut, neighbors)
        except Exception as problem:
            failures.append(problem)
            return 0
        return 1

    counts = (c_uint64 * 2)()
    checked = library.wide_cuts(component, boundary, DELETIONS, adjacency, order(component, boundary),
                                order(transpose_mask(component), transpose_mask(boundary)), verify, sample, counts)
    if failures:
        raise failures[0]
    if not checked:
        raise ValueError(("Detached-target enumeration stopped", component, boundary))
    return [*counts, exact, profiles]


def build_twelve_cut_checker(directory):
    # Reuse the common ordered cut enumeration with the twelve-cut predicate.
    source = (HERE / "wide_cut_acceleration.c").read_text(encoding="utf-8")
    include = '#include "ten_cut_acceleration.c"'
    if source.count(include) != 1 or not source.startswith(include):
        raise ValueError("The cut enumerator's predicate include changed")
    unit = directory / "enumeration.c"
    new_include = f'#include "{(HERE / "twelve_cut_acceleration.c").as_posix()}"'
    unit.write_text(source.replace(include, new_include, 1), encoding="utf-8")
    suffix = ".dll" if platform == "nt" else ".so"
    library = build_checker(directory / ("twelve-cut" + suffix), str(unit))
    library.wide_cuts.argtypes = (c_uint64, c_uint64, c_int, POINTER(c_uint64), POINTER(c_int),
                                 POINTER(c_int), CANDIDATE, CANDIDATE, POINTER(c_uint64))
    library.wide_cuts.restype = c_int
    return library


def verify_twelve_cut_targets(selected=None, minimum_boundary=4):
    start = monotonic()
    verify_large_targets(DELETIONS)
    factor, neighbors = square_geometry()
    adjacency = (c_uint64 * 64)(*(neighbors[1 << i] for i in range(64)))
    catalog = detached_catalog(factor, neighbors, DELETIONS)
    if any(boundary.bit_count() < 4 for boundary in catalog.values()):
        raise ValueError("The graph has a detached component with boundary below four")
    representatives = component_representatives(catalog, square_symmetries(factor))
    reps = tuple((p, b) for p, b in representatives if b.bit_count() >= minimum_boundary
                 and (selected is None or p in selected))
    if not reps or (selected is not None and {p for p, _ in reps} != set(selected)):
        raise ValueError("An unknown component representative was selected")
    names = ("wide_cut_acceleration.c", "twelve_cut_acceleration.c", "ten_cut_acceleration.c",
             "ten_cut_accelerated.py", "ten_cut_checks.py", "wide_cut_frontier.py", "nine_cut_checks.py",
             "square_cut_search.py", "finite_checks.py", "six_cut_checks.py", "support_checks.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["twelve-cut checker"] = Path(__file__).resolve()
    cache_db = Cache()
    results = {}
    with tempfile.TemporaryDirectory(prefix="aimath-pebbling-twelve-") as tmp:
        library = build_twelve_cut_checker(Path(tmp))
        try:
            for i, (part, boundary) in enumerate(reps, 1):
                def valid(row):
                    easy, remaining, exact, profiles = row
                    return easy + remaining > 0 and easy >= 0 and remaining >= exact >= 0 and profiles >= exact

                row = cache_db.verify(
                    "certificate", f"pebbling/square/twelve-cut-target/{part:x}",
                    {"edges": LEMKE[0], "component": part, "boundary": boundary},
                    lambda: scan_component(library, factor, neighbors, adjacency, part, boundary),
                    validate=valid, files=files, assumptions=[], complete=True, configuration={"deletions": DELETIONS},
                )
                results[part] = row
                print(f"Twelve-cut target orbit {i}/{len(reps)}, {part:#x}, boundary {boundary.bit_count()}. "
                      f"{row}. {monotonic() - start:.2f}s elapsed.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    print(f"Twelve-cut results {tuple(map(sum, zip(*results.values(), strict=True)))}.", flush=True)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--component", action="append", type=lambda text: int(text, 0))
    parser.add_argument("--minimum-boundary", type=int, choices=range(4, 13), default=4)
    args = parser.parse_args()
    verify_twelve_cut_targets(args.component, args.minimum_boundary)
