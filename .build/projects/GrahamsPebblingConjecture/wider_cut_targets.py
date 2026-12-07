"""Check roots in detached components after thirteen through fifteen deletions."""

import argparse
from ctypes import c_int, c_uint64
from itertools import combinations
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from fifteen_cut_exceptions import separated_light_lines, verify_fifteen_exceptions
from finite_checks import LEMKE, compositions
from heavy_box_frontier import tight_detached_catalog, verify_heavy_box_large_targets
from nine_cut_checks import component_representatives, equal_line_predecessors, transpose_mask
from six_cut_checks import sites
from square_cut_search import remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, flood
from ten_cut_checks import forest_bound, into_core_forest, largest_relay_block, terminal_solver
from twelve_cut_targets import CANDIDATE, build_twelve_cut_checker
from verify_python import Cache, HERE
from wide_cut_frontier import detached_catalog, verify_large_targets


def robust_core(main, neighbors, connectivity):
    """Keep the larger side and the separator until the induced graph passes every test."""
    while main.bit_count() > connectivity:
        loose = sum(v for v in sites(main) if (neighbors[v] & main).bit_count() < connectivity)
        if loose:
            main ^= loose
            continue
        for count in range(1, connectivity):
            split = False
            for separator in combinations(sites(main), count):
                removed = sum(separator)
                available = main ^ removed
                piece = flood(available & -available, available, neighbors)
                if piece == available:
                    continue
                largest = piece
                available ^= piece
                while available:
                    piece = flood(available & -available, available, neighbors)
                    available ^= piece
                    if piece.bit_count() > largest.bit_count():
                        largest = piece
                main = largest | removed
                split = True
                break
            if split:
                break
        else:
            return main
    return 0


def split_exit(core, outside, relays, neighbors, excess):
    if any(not neighbors[v] & core for v in sites(outside)):
        return False
    for relay in sites(relays):
        for endpoint in sites(neighbors[relay] & outside):
            first = neighbors[endpoint] & core
            if excess >= 14 and first.bit_count() >= 2:
                return True
            if excess >= 15 and first:
                for middle in sites(neighbors[endpoint] & outside):
                    if any(neighbors[middle] & core & ~p for p in sites(first)):
                        return True
    return False


def outside_profiles(core, target, occupied, forest, neighbors, excess, required):
    outside = tuple(sites(occupied & ~core))
    by_target = terminal_solver(target, ALL_SITES ^ core, neighbors, 1)
    checked = 0
    sweep = tuple(reversed(tuple(forest.items())))
    for inside in range(required):
        by_core = terminal_solver(core, ALL_SITES ^ target, neighbors, required - inside)
        for extra in compositions(excess - inside, len(outside)):
            stock = dict(zip(outside, (n + 1 for n in extra), strict=True))
            incoming = stock.copy()
            surplus = inside
            for v, parent in sweep:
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


def verify_wider_cut(target, cut, neighbors, excess):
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
        limit = forest_bound(forest, core, occupied)
        if limit < excess:
            return 0
        if best is None or limit < best[0]:
            best = limit, core, forest
    if best is not None:
        _, core, forest = best
        return outside_profiles(core, target, occupied, forest, neighbors, excess, 3)
    core = robust_core(main, neighbors, 3)
    if core and any(neighbors[z] & core for z in sites(relays)):
        if all(neighbors[v] & core for v in sites(occupied & ~core)):
            return 0
        forest = into_core_forest(core, occupied, allowed, neighbors)
        if forest is not None:
            return outside_profiles(core, target, occupied, forest, neighbors, excess, 5)
    core = robust_core(main, neighbors, 4)
    if core and split_exit(core, occupied & ~core, relays, neighbors, excess):
        return 0
    raise ValueError(("No relay core for a detached target", target, cut))


def scan_wider_component(library, factor, neighbors, adjacency, part, boundary, size, exceptions):
    def order(mask, border):
        return (c_int * 8)(*(-1 if p is None else p for p in equal_line_predecessors(factor, mask, border)))

    error = []
    exact = profiles = 0

    @CANDIDATE
    def verify(cut):
        nonlocal exact, profiles
        try:
            count = 0 if cut in exceptions else verify_wider_cut(part, cut, neighbors, size + 1)
        except Exception as problem:
            error.append(problem)
            return 0
        profiles += count
        exact += count > 0
        return 1

    @CANDIDATE
    def sample(cut):
        try:
            if cut not in exceptions:
                verify_wider_cut(part, cut, neighbors, size + 1)
        except Exception as problem:
            error.append(problem)
            return 0
        return 1

    counts = (c_uint64 * 2)()
    done = library.wide_cuts(part, boundary, size, adjacency, order(part, boundary),
                             order(transpose_mask(part), transpose_mask(boundary)), verify, sample, counts)
    if error:
        raise error[0]
    if not done:
        raise ValueError(("Detached-target census stopped", part, boundary, size))
    return [*counts, exact, profiles]


def verify_wider_targets(size, selected=None, root=None, minimum_boundary=4):
    start = monotonic()
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    exceptions = set()
    if size == 13:
        verify_large_targets(size)
        catalog = detached_catalog(factor, neighbors, size)
    else:
        verify_heavy_box_large_targets(size)
        catalog = tight_detached_catalog(factor, neighbors, size)
        if size == 15:
            verify_fifteen_exceptions()
            exceptions = separated_light_lines(neighbors, action)
    orbit = ALL_SITES if root is None else sum({p[root] for p in action})
    reps = tuple((p, b) for p, b in component_representatives(catalog, action)
                 if p & orbit and b.bit_count() >= minimum_boundary and (selected is None or p in selected))
    if not reps or (selected is not None and {p for p, _ in reps} != set(selected)):
        raise ValueError("An unknown detached component representative was selected")
    names = ("wide_cut_acceleration.c", "twelve_cut_acceleration.c", "ten_cut_acceleration.c",
             "ten_cut_accelerated.py", "ten_cut_checks.py", "twelve_cut_targets.py", "wide_cut_frontier.py",
             "nine_cut_checks.py", "square_cut_search.py", "finite_checks.py", "six_cut_checks.py",
             "support_checks.py", "heavy_box_frontier.py", "fifteen_cut_exceptions.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["wider detached-target checker"] = Path(__file__).resolve()
    adjacency = (c_uint64 * 64)(*(neighbors[1 << i] for i in range(64)))
    cache_db = Cache()
    results = {}
    with TemporaryDirectory(prefix="aimath-detached-frontier-") as tmp:
        library = build_twelve_cut_checker(Path(tmp))
        try:
            for i, (part, boundary) in enumerate(reps, 1):
                def valid(row):
                    easy, remaining, exact, profiles = row
                    return easy + remaining > 0 and easy >= 0 and remaining >= exact >= 0 and profiles >= exact

                row = cache_db.verify(
                    "certificate", f"pebbling/square/wider-detached-target/{size}/{part:x}",
                    {"edges": LEMKE[0], "component": part, "boundary": boundary},
                    lambda: scan_wider_component(library, factor, neighbors, adjacency, part,
                                                 boundary, size, exceptions),
                    validate=valid, files=files, configuration={"deletions": size}, assumptions=[], complete=True,
                )
                results[part] = row
                print(f"Detached-target orbit {i}/{len(reps)}, {part:#x}, boundary {boundary.bit_count()}. "
                      f"{row}. {monotonic() - start:.2f}s elapsed.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    print(f"Results for {size} deletions {tuple(map(sum, zip(*results.values(), strict=True)))}.", flush=True)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(13, 14, 15))
    parser.add_argument("--component", action="append", type=lambda text: int(text, 0))
    parser.add_argument("--root", type=int, choices=range(64))
    parser.add_argument("--minimum-boundary", type=int, choices=range(4, 16), default=4)
    args = parser.parse_args()
    verify_wider_targets(args.size, args.component, args.root, args.minimum_boundary)
