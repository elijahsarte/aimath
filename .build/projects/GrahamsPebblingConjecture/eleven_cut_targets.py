"""Exact detached-target check for eleven deleted sites in the Lemke square."""

import argparse
from ctypes import CFUNCTYPE, POINTER, c_int, c_uint64
from os import name as platform
from pathlib import Path
import tempfile
from time import monotonic

from finite_checks import LEMKE
from nine_cut_checks import component_representatives, equal_line_predecessors, transpose_mask
from square_cut_search import square_geometry, square_symmetries
from ten_cut_accelerated import build_checker, compare_python
from ten_cut_checks import verify_detached_target
from verify_python import Cache, HERE
from wide_cut_frontier import detached_catalog, verify_large_targets


def scan_component(lib, factor, neighbors, adjacency, component, boundary, size):
    callback = CFUNCTYPE(c_int, c_uint64)
    lib.wide_cuts.argtypes = (c_uint64, c_uint64, c_int, POINTER(c_uint64), POINTER(c_int),
                             POINTER(c_int), callback, callback, POINTER(c_uint64))
    lib.wide_cuts.restype = c_int
    row_predecessors = equal_line_predecessors(factor, component, boundary)
    column_predecessors = equal_line_predecessors(factor, transpose_mask(component), transpose_mask(boundary))
    error = []
    profiles = exact_cuts = 0

    @callback
    def verify(cut):
        nonlocal profiles, exact_cuts
        try:
            # At eleven deletions there are twelve excess pebbles. The
            # ten-cut routing check needs only eleven, and the light-line
            # relay-cover certificate still gives every donor a two-edge exit.
            checked = verify_detached_target(component, cut, neighbors)
        except Exception as problem:
            error.append(problem)
            return 0
        profiles += checked
        exact_cuts += checked > 0
        return 1

    @callback
    def sample(cut):
        try:
            compare_python(component, cut, neighbors)
        except Exception as problem:
            error.append(problem)
            return 0
        return 1

    def indices(predecessors):
        return (c_int * 8)(*(-1 if p is None else p for p in predecessors))

    counts = (c_uint64 * 2)()
    success = lib.wide_cuts(component, boundary, size, adjacency, indices(row_predecessors),
                            indices(column_predecessors), verify, sample, counts)
    if error:
        raise error[0]
    if not success:
        raise ValueError(("Detached-target enumeration stopped", component, boundary))
    return [*counts, exact_cuts, profiles]


def verify_eleven_cut_targets(minimum_boundary=4):
    start = monotonic()
    coverage = verify_large_targets(11)
    if coverage["exact_cuts"] != 0:
        raise ValueError("Some donor vertices require a longer exit into the large component")
    factor, neighbors = square_geometry()
    adjacency = (c_uint64 * 64)(*(neighbors[1 << i] for i in range(64)))
    boundaries = detached_catalog(factor, neighbors, 11)
    reps = tuple((part, boundary) for part, boundary in
                 component_representatives(boundaries, square_symmetries(factor))
                 if boundary.bit_count() >= minimum_boundary)
    names = ("wide_cut_acceleration.c", "ten_cut_acceleration.c", "ten_cut_accelerated.py", "ten_cut_checks.py",
             "wide_cut_frontier.py", "nine_cut_checks.py", "square_cut_search.py", "finite_checks.py",
             "six_cut_checks.py", "support_checks.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["eleven-cut target checker"] = Path(__file__).resolve()
    cache_db = Cache()
    rows = []
    with tempfile.TemporaryDirectory(prefix="aimath-pebbling-wide-") as directory:
        extension = ".dll" if platform == "nt" else ".so"
        lib = build_checker(Path(directory) / ("wide-cut" + extension), "wide_cut_acceleration.c")
        try:
            control = scan_component(lib, factor, neighbors, adjacency, 8, neighbors[8], 10)
            if control != [809355, 4912, 39, 330]:
                raise ValueError(("Independent cut enumeration disagrees on the ten-cut control", control))
            for i, (part, boundary) in enumerate(reps, 1):
                def compute():
                    return scan_component(lib, factor, neighbors, adjacency, part, boundary, 11)

                def valid(row):
                    easy, remaining, exact, profiles = row
                    return easy + remaining > 0 and remaining >= exact >= 0 and profiles >= exact

                row = cache_db.verify("certificate", f"pebbling/square/eleven-cut-target/{part:x}",
                                      {"edges": LEMKE[0], "component": part, "boundary": boundary}, compute,
                                      validate=valid, files=files, assumptions=[], complete=True,
                                      configuration={"deletions": 11})
                rows.append(row)
                print(f"Eleven-cut target orbit {i}/{len(reps)}. {row}. {monotonic() - start:.2f}s elapsed.",
                      flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(lib._handle)
    print(f"Eleven-cut results {tuple(map(sum, zip(*rows, strict=True)))} after {monotonic() - start:.2f}s.")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minimum-boundary", type=int, choices=range(4, 12), default=4)
    verify_eleven_cut_targets(parser.parse_args().minimum_boundary)
