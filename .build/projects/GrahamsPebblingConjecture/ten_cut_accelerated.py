"""Verify the five lowest-boundary target orbits by an integer bit-set shortcut."""

from ctypes import CDLL, POINTER, c_int, c_uint64
from os import name as platform
from pathlib import Path
import subprocess
import tempfile
from time import monotonic

from finite_checks import LEMKE
from nine_cut_checks import component_representatives, ordered_extensions
from six_cut_checks import biconnected, sites
from square_cut_search import off_core_components, remaining_components, square_geometry, square_symmetries
from ten_cut_checks import verify_detached_target, verify_square_ten_fragments
from verify_python import Cache, HERE


def build_checker(output, source="ten_cut_acceleration.c"):
    pin = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    prefix = Path(subprocess.check_output(["elan", "run", pin, "lean", "--print-prefix"],
                                          encoding="utf-8").strip())
    options = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-shared"]
    if platform == "nt":
        compiler = prefix / "bin" / "clang.exe"
        options.extend([f"--sysroot={prefix}", "-L", str(prefix / "lib"), "-fuse-ld=lld"])
    else:
        compiler = prefix / "bin" / "clang"
        if not compiler.is_file():
            compiler = "clang"
        options.append("-fPIC")
    subprocess.run([str(compiler), *options, "-o", str(output), str(HERE / source)],
                   check=True)
    lib = CDLL(str(output))
    lib.easy_cut.argtypes = (c_uint64, c_uint64, POINTER(c_uint64))
    lib.easy_cut.restype = c_int
    return lib


def compare_python(component, cut, neighbors):
    *fringe, largest = remaining_components(neighbors, cut)
    if component not in fringe or sum(part.bit_count() for part in fringe if part != component) > 1:
        raise ValueError(("Shortcut misidentified the other components", component, cut))
    relays = 0
    for v in sites(component):
        relays |= neighbors[v] & cut
    if not any(biconnected(largest | relay, neighbors) for relay in sites(relays)):
        raise ValueError(("Disagreement on the two-connected relay", component, cut))


def verify_low_boundary_targets():
    start = monotonic()
    verify_square_ten_fragments()
    factor, neighbors = square_geometry()
    boundaries, _ = off_core_components(neighbors, 10)
    reps = tuple((part, boundary) for part, boundary in
                 component_representatives(boundaries, square_symmetries(factor))
                 if boundary.bit_count() < 6)
    names = ("ten_cut_acceleration.c", "ten_cut_checks.py", "nine_cut_checks.py", "square_cut_search.py",
             "finite_checks.py", "six_cut_checks.py", "support_checks.py", "lean-toolchain")
    inputs = {name: HERE / name for name in names}
    inputs["checker"] = Path(__file__).resolve()

    def compute():
        with tempfile.TemporaryDirectory(prefix="aimath-pebbling-cuts-") as tmp:
            suffix = ".dll" if platform == "nt" else ".so"
            lib = build_checker(Path(tmp) / ("cut-checker" + suffix))
            adjacency = (c_uint64 * 64)(*(neighbors[1 << i] for i in range(64)))
            rows = []
            try:
                for part, boundary in reps:
                    easy = other = exact = profiles = 0
                    for extra in ordered_extensions(factor, part, boundary, 10):
                        cut = boundary | extra
                        if lib.easy_cut(part, cut, adjacency):
                            if easy % 10_000 == 0:
                                compare_python(part, cut, neighbors)
                            easy += 1
                        else:
                            checked = verify_detached_target(part, cut, neighbors)
                            other += 1
                            exact += checked > 0
                            profiles += checked
                    rows.append([easy, other, exact, profiles])
                    print(f"Ten-cut low-boundary component {part:#x} verified {rows[-1]} "
                          f"in {monotonic() - start:.2f}s.", flush=True)
            finally:
                if platform == "nt":
                    from _ctypes import FreeLibrary
                    FreeLibrary(lib._handle)
        return rows

    def valid(rows):
        return len(rows) == len(reps) and all(
            easy > 0 and other >= exact >= 0 and profiles >= exact for easy, other, exact, profiles in rows)

    rows = Cache().verify("checker", "pebbling/square/low-boundary-ten-cut-targets",
                          {"edges": LEMKE[0], "components": reps}, compute, files=inputs,
                          validate=valid, assumptions=[], complete=True, configuration={"deletions": 10})
    print(f"Ten-cut low-boundary results {tuple(map(sum, zip(*rows, strict=True)))}. "
          f"Verification took {monotonic() - start:.2f}s.")
    return rows


if __name__ == "__main__":
    verify_low_boundary_targets()
