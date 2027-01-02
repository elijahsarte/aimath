"""Reduce the cut census when the target lies in the only detached component."""

import argparse
from ctypes import c_uint64
from itertools import combinations
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from fifteen_cut_exceptions import separated_light_lines, verify_fifteen_exceptions
from finite_checks import LEMKE
from heavy_box_frontier import tight_detached_catalog
from nine_cut_checks import component_representatives
from six_cut_checks import sites
from square_cut_search import remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES
from twelve_cut_targets import build_twelve_cut_checker
from verify_python import Cache, HERE
from wide_cut_frontier import detached_catalog
from wider_cut_targets import verify_wider_cut


def inclusion_minimal(masks):
    keep = set()
    for mask in sorted(masks, key=int.bit_count):
        subset = mask
        while subset:
            subset = (subset - 1) & mask
            if subset in keep:
                break
        else:
            keep.add(mask)
    return keep


def relay_obstructions(target, border, relay, size, catalog, neighbors):
    """Necessary hole sets if this restored relay cannot serve its occupied block."""
    possible_neighbors = neighbors[relay] & ~(target | border)
    masks = {possible_neighbors ^ v for v in sites(possible_neighbors)} if possible_neighbors else {0}
    for part, boundary in catalog.items():
        if part & (border ^ relay) or boundary & relay:
            continue
        if part & relay:
            if part & target != target:
                continue
        elif part & target:
            continue
        for articulation in sites(boundary & ~(border | target)):
            holes = (boundary ^ articulation) | border
            if holes.bit_count() > size:
                continue
            if not part & relay:
                direct = neighbors[articulation] & part
                near = direct
                for v in sites(direct):
                    near |= neighbors[v] & part
                if near == part:
                    continue
            masks.add(holes ^ border)
    return inclusion_minimal(masks)


def necessary_cuts(target, border, size, catalog, neighbors):
    extra = size - border.bit_count()
    if extra <= 2:
        masks = {0}
    else:
        conditions = sorted((relay_obstructions(target, border, z, size, catalog, neighbors)
                             for z in sites(border)), key=len)
        masks = conditions[0]
        for choices in conditions[1:]:
            masks = inclusion_minimal({a | b for a in masks for b in choices if (a | b).bit_count() <= extra})
            if not masks:
                break
    cuts = set()
    for mask in masks:
        fixed = border | mask
        if fixed & target:
            continue
        free = tuple(sites(ALL_SITES & ~(fixed | target)))
        cuts.update(fixed | sum(chosen) for chosen in combinations(free, size - fixed.bit_count()))
    return cuts


def check_sole_component(target, border, size, catalog, neighbors, exceptions, library, packed):
    candidates = necessary_cuts(target, border, size, catalog, neighbors)
    exact = profiles = 0
    for cut in sorted(candidates):
        if cut in exceptions or library.easy_cut(target, cut, packed):
            continue
        remaining = remaining_components(neighbors, cut)
        if len(remaining) == 2 and remaining[0] == target:
            exact += 1
            profiles += verify_wider_cut(target, cut, neighbors, size + 1)
    return [len(candidates), exact, profiles]


def verify_sole_targets(size, roots=None, singleton=False):
    start = monotonic()
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    catalog = (detached_catalog(factor, neighbors, size) if size == 13
               else tight_detached_catalog(factor, neighbors, size))
    exceptions = set()
    if size == 15:
        verify_fifteen_exceptions()
        exceptions = separated_light_lines(neighbors, action)
        for cut in exceptions:
            *detached, _ = remaining_components(neighbors, cut)
            for part in detached:
                boundary = 0
                for v in sites(part):
                    boundary |= neighbors[v] & cut
                catalog[part] = boundary
    root_orbits = ALL_SITES if roots is None else sum({p[root] for root in roots for p in action})
    reps = tuple((part, border) for part, border in component_representatives(catalog, action)
                 if part & root_orbits and (not singleton or part.bit_count() == 1))
    if not reps:
        raise ValueError("No detached component matches the selected root orbits")
    packed = (c_uint64 * 64)(*(neighbors[1 << i] for i in range(64)))
    names = ("fifteen_cut_exceptions.py", "finite_checks.py", "heavy_box_frontier.py", "nine_cut_checks.py",
             "six_cut_checks.py", "square_cut_search.py", "support_checks.py", "ten_cut_checks.py",
             "ten_cut_acceleration.c", "ten_cut_accelerated.py", "twelve_cut_acceleration.c",
             "twelve_cut_targets.py", "wide_cut_acceleration.c", "wide_cut_frontier.py",
             "wider_cut_targets.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["sole detached-target checker"] = Path(__file__).resolve()
    cache_db = Cache()
    verified = {}
    with TemporaryDirectory(prefix="aimath-sole-target-") as tmp:
        library = build_twelve_cut_checker(Path(tmp))
        try:
            for i, (part, border) in enumerate(reps, 1):
                data = {"edges": LEMKE[0], "target_component": part, "boundary": border}
                row = cache_db.verify(
                    "certificate", f"pebbling/square/sole-detached/{size}/{part:x}", data,
                    lambda: check_sole_component(part, border, size, catalog, neighbors, exceptions, library, packed),
                    validate=lambda result: len(result) == 3 and result[0] >= result[1] >= 0 and result[2] >= 0,
                    files=files, configuration={"deletions": size}, assumptions=[], complete=True,
                )
                verified[part] = row
                print(f"Sole detached component {i}/{len(reps)}, {part:#x}, {size} deletions. "
                      f"{row}. {monotonic() - start:.2f}s elapsed.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    return verified


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(13, 14, 15))
    parser.add_argument("--root", action="append", type=int, choices=range(64))
    parser.add_argument("--singleton", action="store_true")
    args = parser.parse_args()
    verify_sole_targets(args.size, args.root, args.singleton)
