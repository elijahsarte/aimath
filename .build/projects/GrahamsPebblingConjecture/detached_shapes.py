"""Check a detached target by grouping the other components of each cut."""

import argparse
from ctypes import c_uint64
from functools import cache
from itertools import combinations
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from fifteen_cut_exceptions import separated_light_lines, verify_fifteen_exceptions
from finite_checks import LEMKE
from forest_stock import path_prices, retained_excess
from heavy_box_frontier import tight_detached_catalog
from six_cut_checks import sites
from sole_detached_target import inclusion_minimal, relay_obstructions
from square_cut_search import image, remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES
from ten_cut_checks import into_core_forest, largest_relay_block
from twelve_cut_targets import build_twelve_cut_checker
from verify_python import Cache, HERE
from wider_cut_targets import robust_core, verify_wider_cut


def join_hole_choices(left, right, budget):
    return inclusion_minimal({a | b for a in left for b in right if (a | b).bit_count() <= budget})


def gate_obstructions(neighbors, lobes, budget):
    """Cover every possible attachment by a hole or by a detached lobe."""
    choices = [(v, v) for v in sites(neighbors)]
    choices.extend((neighbors & part, holes) for part, holes in lobes if neighbors & part)

    @cache
    def cover(uncovered):
        if not uncovered:
            return {0}
        first = uncovered & -uncovered
        return inclusion_minimal({holes | rest for reach, holes in choices if reach & first
                                  for rest in cover(uncovered & ~reach)
                                  if (holes | rest).bit_count() <= budget})

    return cover(neighbors)


def minimal_gate_covers(other, border, maximum, neighbors):
    patches = [(z, neighbors[z] & other) for z in sites(border) if neighbors[z] & other]
    covered = []
    for count in range(1, maximum + 1):
        for picked in combinations(patches, count):
            union = gates = 0
            for site, patch in picked:
                union |= patch
                gates |= site
            if union == other and all(old & gates != old for old in covered):
                covered.append(gates)
    return covered


def relay_failure_choices(target, other, border, relay, size, catalog, neighbors):
    if not other:
        return relay_obstructions(target, border, relay, size, catalog, neighbors)
    # If the core of the restored relay covers every donor within two steps,
    # at most this many empty first-level vertices can retain a pebble each.
    covers = minimal_gate_covers(other, border, (size - 8) // 2, neighbors)
    if not covers:
        return {0}
    budget = size - border.bit_count()
    outside = target | other
    available = neighbors[relay] & ~(outside | border)
    failure = {available ^ v for v in sites(available)} if available else {0}
    lobes = []
    for part, boundary in catalog.items():
        if part & (border ^ relay) or boundary & relay:
            continue
        if part & relay:
            if part & target != target:
                continue
        elif part & outside:
            continue
        for articulation in sites(boundary & ~(border | outside)):
            holes = (boundary ^ articulation) & ~border
            if holes.bit_count() > budget:
                continue
            if part & relay:
                failure.add(holes)
                continue
            lobes.append((part, holes))
            first = neighbors[articulation] & part
            near = first
            for v in sites(first):
                near |= neighbors[v] & part
            if near != part:
                failure.add(holes)

    all_gates = 0
    for group in covers:
        all_gates |= group
    blocked = {relay: set()}
    for z in sites(all_gates & ~relay):
        blocked[z] = gate_obstructions(neighbors[z] & ~(outside | border), lobes, budget)
    unusable = {0}
    for options in sorted((set().union(*(blocked[z] for z in sites(group))) for group in covers), key=len):
        unusable = join_hole_choices(unusable, options, budget)
        if not unusable:
            break
    return inclusion_minimal(failure | unusable)


def component_patterns(target, border, size, catalog, action):
    """Use exact fringe shapes for small boundaries and prefixes for larger ones."""
    choices = tuple((part, boundary) for part, boundary in sorted(catalog.items())
                    if not part & (target | border) and (border | boundary).bit_count() <= size)

    def visit(start, parts, occupied, holes):
        complete = holes.bit_count() < size - 3
        if all(tuple(sorted(image(part, p) for part in parts)) >= parts for p in action):
            yield parts, occupied, holes, complete
        if not complete:
            return
        for j in range(start, len(choices)):
            part, boundary = choices[j]
            union = holes | boundary
            if not part & (occupied | holes) and union.bit_count() <= size:
                yield from visit(j + 1, (*parts, part), occupied | part, union)

    yield from visit(0, (), 0, border)


def candidate_cuts(target, other, complete, base, border, size, catalog, neighbors):
    masks = {0}
    if complete:
        conditions = sorted((relay_failure_choices(target, other, base, z, size, catalog, neighbors)
                             for z in sites(border)), key=len)
        budget = size - base.bit_count()
        for condition in conditions:
            masks = join_hole_choices(masks, condition, budget)
            if not masks:
                return
    for mask in sorted(masks):
        if mask & (target | other):
            continue
        fixed = base | mask
        free = tuple(sites(ALL_SITES & ~(target | other | fixed)))
        for chosen in combinations(free, size - fixed.bit_count()):
            yield fixed | sum(chosen)


def stock_forest_solves(target, border, cut, main, neighbors, excess):
    allowed = ALL_SITES ^ target
    occupied = allowed & ~cut
    core_candidates = []
    for z in sites(border):
        block = largest_relay_block(z, occupied | z, neighbors)
        if block.bit_count() >= 3 and block & main:
            core_candidates.append((block ^ z, 3))
    core = robust_core(main, neighbors, 3)
    if core and any(neighbors[z] & core for z in sites(border)):
        core_candidates.append((core, 5))
    prices = path_prices(target, ALL_SITES, neighbors)
    caps = {v: price - 1 for v, price in prices.items() if occupied & v}
    for core, required in core_candidates:
        forest = into_core_forest(core, occupied, allowed, neighbors)
        if forest is not None and retained_excess(forest, core, occupied, caps, excess, required) < excess:
            return True
    return False


def check_patterns(target, border, size, catalog, action, neighbors, exceptions, library, packed):
    counts = [0, 0, 0, 0, 0]
    for parts, other, base, complete in component_patterns(target, border, size, catalog, action):
        counts[0] += 1
        for cut in candidate_cuts(target, other, complete, base, border, size, catalog, neighbors):
            counts[1] += 1
            if cut in exceptions or library.easy_cut(target, cut, packed):
                continue
            *detached, main = remaining_components(neighbors, cut)
            if target not in detached or (complete and tuple(sorted(detached)) != tuple(sorted((target, *parts)))):
                continue
            counts[2] += 1
            if stock_forest_solves(target, border, cut, main, neighbors, size + 1):
                counts[3] += 1
                continue
            counts[4] += verify_wider_cut(target, cut, neighbors, size + 1)
    return counts


def verify_detached_shapes(size, targets):
    start = monotonic()
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    catalog = tight_detached_catalog(factor, neighbors, size)
    exceptions = set()
    if size == 15:
        verify_fifteen_exceptions()
        exceptions = separated_light_lines(neighbors, action)
        for cut in exceptions:
            *detached, _ = remaining_components(neighbors, cut)
            for part in detached:
                catalog[part] = cut & _boundary(part, neighbors)
    if any(t not in catalog for t in targets):
        raise ValueError("A selected target mask is missing from the detached catalog")

    dependencies = ("fifteen_cut_exceptions.py", "finite_checks.py", "forest_stock.py", "heavy_box_frontier.py",
                    "nine_cut_checks.py", "six_cut_checks.py", "sole_detached_target.py", "square_cut_search.py",
                    "support_checks.py", "ten_cut_acceleration.c", "ten_cut_accelerated.py", "ten_cut_checks.py",
                    "twelve_cut_acceleration.c", "twelve_cut_targets.py", "wide_cut_acceleration.c",
                    "wide_cut_frontier.py", "wider_cut_targets.py", "lean-toolchain")
    files = {name: HERE / name for name in dependencies}
    files["detached shape checker"] = Path(__file__).resolve()
    cache_db = Cache()
    packed = (c_uint64 * 64)(*(neighbors[1 << i] for i in range(64)))
    results = {}
    with TemporaryDirectory(prefix="aimath-detached-shapes-") as directory:
        library = build_twelve_cut_checker(Path(directory))
        try:
            for target in targets:
                border = catalog[target]
                stabilizer = tuple(p for p in action if image(target, p) == target)
                counts = cache_db.verify(
                    "certificate", f"pebbling/square/detached-shapes/{size}/{target:x}",
                    {"edges": LEMKE[0], "target": target, "boundary": border},
                    lambda: check_patterns(target, border, size, catalog, stabilizer, neighbors,
                                           exceptions, library, packed),
                    validate=lambda row: len(row) == 5 and row[0] > 0 and row[1] >= row[2] >= row[3] >= 0
                    and row[4] >= 0,
                    files=files, configuration={"deletions": size}, assumptions=[], complete=True,
                )
                results[target] = counts
                print(f"Detached shapes for {target:#x} with {size} deletions, {counts}, "
                      f"{monotonic() - start:.2f}s.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    return results


def _boundary(component, neighbors):
    boundary = 0
    for v in sites(component):
        boundary |= neighbors[v]
    return boundary & ~component


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(14, 15))
    parser.add_argument("--component", type=lambda value: int(value, 0), action="append", required=True)
    args = parser.parse_args()
    verify_detached_shapes(args.size, args.component)
