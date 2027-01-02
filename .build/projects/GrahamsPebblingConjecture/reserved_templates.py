"""Combine detached component templates with reserve-aware cut routing."""

import argparse
from ctypes import c_uint64
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from detached_shapes import candidate_cuts, component_patterns
from fifteen_cut_exceptions import separated_light_lines, verify_fifteen_exceptions
from finite_checks import LEMKE
from heavy_box_frontier import tight_detached_catalog
from reserved_cuts import certify_reserved_cut
from six_cut_checks import sites
from square_cut_search import image, remaining_components, square_geometry, square_symmetries
from twelve_cut_targets import build_twelve_cut_checker
from verify_python import Cache, HERE
from wider_cut_targets import verify_wider_cut


def verify_templates(target, border, size, catalog, action, neighbors, exceptions, library, packed):
    counts = [0, 0, 0, 0, 0]
    for parts, other, holes, complete in component_patterns(target, border, size, catalog, action):
        counts[0] += 1
        for cut in candidate_cuts(target, other, complete, holes, border, size, catalog, neighbors):
            counts[1] += 1
            if cut in exceptions or library.easy_cut(target, cut, packed):
                continue
            *detached, _ = remaining_components(neighbors, cut)
            if target not in detached or (complete and tuple(sorted(detached)) != tuple(sorted((target, *parts)))):
                continue
            counts[2] += 1
            try:
                profiles = certify_reserved_cut(target, cut, neighbors, size + 1)
            except ValueError:
                profiles = verify_wider_cut(target, cut, neighbors, size + 1)
            counts[3] += profiles > 0
            counts[4] += profiles
    return counts


def verify_reserved_templates(size, targets):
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
                boundary = 0
                for v in sites(part):
                    boundary |= neighbors[v] & cut
                catalog[part] = boundary
    if any(t not in catalog for t in targets):
        raise ValueError("Selected target component is absent from the catalog")

    dependencies = ("detached_shapes.py", "fifteen_cut_exceptions.py", "finite_checks.py", "forest_stock.py",
                    "heavy_box_frontier.py", "nine_cut_checks.py", "reserve_prices.py", "reserved_cuts.py",
                    "six_cut_checks.py", "sole_detached_target.py", "square_cut_search.py", "support_checks.py",
                    "ten_cut_acceleration.c", "ten_cut_accelerated.py", "ten_cut_checks.py", "twelve_cut_acceleration.c",
                    "twelve_cut_targets.py", "wide_cut_acceleration.c", "wide_cut_frontier.py", "wider_cut_targets.py",
                    "lean-toolchain")
    files = {path: HERE / path for path in dependencies}
    files["reserved detached target templates"] = Path(__file__).resolve()
    packed = (c_uint64 * 64)(*(neighbors[1 << v] for v in range(64)))
    cache_db = Cache()
    result = {}
    with TemporaryDirectory(prefix="aimath-reserved-templates-") as directory:
        library = build_twelve_cut_checker(Path(directory))
        try:
            for target in targets:
                border = catalog[target]
                stabilizer = tuple(p for p in action if image(target, p) == target)
                row = cache_db.verify(
                    "certificate", f"pebbling/square/reserved-templates/{size}/{target:x}",
                    {"edges": LEMKE[0], "target": target, "border": border},
                    lambda: verify_templates(target, border, size, catalog, stabilizer, neighbors,
                                             exceptions, library, packed),
                    validate=lambda x: len(x) == 5 and x[0] > 0 and x[1] >= x[2] >= x[3] >= 0 and x[4] >= x[3],
                    files=files, configuration={"deletions": size}, assumptions=[], complete=True,
                )
                result[target] = row
                print(f"Verified reserved templates for {target:#x} with {size} deletions, "
                      f"{row}, {monotonic() - start:.2f}s.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(14, 15))
    parser.add_argument("--component", type=lambda text: int(text, 0), action="append", required=True)
    args = parser.parse_args()
    verify_reserved_templates(args.size, args.component)
