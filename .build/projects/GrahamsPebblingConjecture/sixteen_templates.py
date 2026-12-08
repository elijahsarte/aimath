"""Check detached target components for a root with sixteen other holes."""

import argparse
from ctypes import c_uint64
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from fifteen_cut_exceptions import separated_light_lines
from finite_checks import LEMKE
from heavy_box_frontier import tight_detached_catalog
from nine_cut_checks import component_representatives
from reserved_templates import verify_templates
from six_cut_checks import sites
from sixteen_detached import verify_sixteen_detached
from square_cut_search import COLUMNS, ROWS, image, remaining_components, square_geometry, square_symmetries
from support_checks import flood
from twelve_cut_targets import build_twelve_cut_checker
from verify_python import Cache, HERE


SIZE = 16


def complete_catalog(factor, neighbors, exceptions):
    catalog = tight_detached_catalog(factor, neighbors, SIZE)

    def add(part):
        boundary = 0
        for v in sites(part):
            boundary |= neighbors[v]
        boundary &= ~part
        if boundary.bit_count() <= SIZE:
            catalog[part] = boundary

    # When every line has two holes, each detached component lies in one
    # of these strips and outside the four connected transverse lines.
    for strip in (ROWS[0] | ROWS[1], COLUMNS[0] | COLUMNS[1]):
        part = strip
        while part:
            if part not in catalog and part.bit_count() <= 8 and flood(part & -part, part, neighbors) == part:
                add(part)
            part = (part - 1) & strip
    for cut in exceptions:
        for part in remaining_components(neighbors, cut)[:-1]:
            add(part)
    return catalog


def verify_sixteen_templates(root, low, high):
    started = monotonic()
    names = ("detached_shapes.py", "fifteen_cut_exceptions.py", "finite_checks.py", "forest_stock.py",
             "heavy_box_frontier.py", "nine_cut_checks.py", "reserve_prices.py", "reserved_cuts.py",
             "reserved_templates.py", "sixteen_detached.py", "six_cut_checks.py", "sole_detached_target.py",
             "square_cut_search.py", "support_checks.py", "ten_cut_acceleration.c", "ten_cut_accelerated.py",
             "ten_cut_checks.py", "twelve_cut_acceleration.c", "twelve_cut_targets.py", "wide_cut_acceleration.c",
             "wide_cut_frontier.py", "wider_cut_targets.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["sixteen-hole template checker"] = Path(__file__).resolve()

    def compute():
        verify_sixteen_detached()
        factor, neighbors = square_geometry()
        action = square_symmetries(factor)
        exceptions = separated_light_lines(neighbors, action, SIZE)
        catalog = complete_catalog(factor, neighbors, exceptions)
        orbit = sum({p[root] for p in action})
        selected = tuple((part, border) for part, border in component_representatives(catalog, action)
                         if part & orbit and low <= border.bit_count() <= high)
        if not selected:
            raise ValueError("No components in the selected boundary interval")
        packed = (c_uint64 * 64)(*(neighbors[1 << v] for v in range(64)))
        counts = [0] * 5
        with TemporaryDirectory(prefix="aimath-sixteen-templates-") as directory:
            library = build_twelve_cut_checker(Path(directory))
            try:
                for i, (target, border) in enumerate(selected, 1):
                    stabilizer = tuple(p for p in action if image(target, p) == target)
                    row = verify_templates(target, border, SIZE, catalog, stabilizer, neighbors,
                                           exceptions, library, packed)
                    counts = [x + y for x, y in zip(counts, row, strict=True)]
                    if i % 100 == 0 or i == len(selected):
                        print(f"Checked {i} of {len(selected)} components, {counts}, "
                              f"{monotonic() - started:.2f}s.", flush=True)
            finally:
                if platform == "nt":
                    from _ctypes import FreeLibrary
                    FreeLibrary(library._handle)
        return [len(selected), *counts]

    result = Cache().verify(
        "checker", f"pebbling/square/sixteen-templates/{root}/{low}-{high}",
        {"edges": LEMKE[0], "root": root, "min_boundary": low, "max_boundary": high},
        compute, validate=lambda row: len(row) == 6 and row[1] >= row[0] > 0 and row[2] >= row[3] >= row[4] >= 0
        and row[5] >= row[4],
        files=files, configuration={"deletions": SIZE}, assumptions=[], complete=True,
    )
    print(f"Sixteen-hole target templates for root {root} and boundary {low}-{high}: {result}.", flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=int, choices=range(64))
    parser.add_argument("--minimum-boundary", type=int, choices=range(4, SIZE + 1), default=4)
    parser.add_argument("--maximum-boundary", type=int, choices=range(4, SIZE + 1), default=SIZE)
    args = parser.parse_args()
    if args.maximum_boundary < args.minimum_boundary:
        raise ValueError("Boundary interval is reversed")
    verify_sixteen_templates(args.root, args.minimum_boundary, args.maximum_boundary)
