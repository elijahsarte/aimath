"""Check detached targets of all sixteen-hole cuts that separate light lines."""

from ctypes import c_uint64
from os import name as platform
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from fifteen_cut_exceptions import separated_light_lines
from finite_checks import LEMKE
from reserved_cuts import certify_reserved_cut
from square_cut_search import image, remaining_components, square_geometry, square_symmetries
from twelve_cut_targets import build_twelve_cut_checker
from verify_python import Cache, HERE


DELETIONS = 16


def verify_sixteen_detached():
    start = monotonic()
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    cuts = separated_light_lines(neighbors, action, DELETIONS)
    if len(cuts) != 29038:
        raise ValueError("Unexpected census of light-line separators")
    dependencies = ("fifteen_cut_exceptions.py", "finite_checks.py", "forest_stock.py", "nine_cut_checks.py",
                    "reserve_prices.py", "reserved_cuts.py", "six_cut_checks.py", "square_cut_search.py",
                    "support_checks.py", "ten_cut_acceleration.c", "ten_cut_accelerated.py", "ten_cut_checks.py",
                    "twelve_cut_acceleration.c", "twelve_cut_targets.py", "wide_cut_acceleration.c",
                    "wide_cut_frontier.py", "wider_cut_targets.py", "heavy_box_frontier.py", "lean-toolchain")
    files = {name: HERE / name for name in dependencies}
    files["sixteen-hole detached target checker"] = Path(__file__).resolve()
    adjacency = (c_uint64 * 64)(*(neighbors[1 << v] for v in range(64)))
    cache_db = Cache()
    native = exact = hard = profiles = orbits = 0
    with TemporaryDirectory(prefix="aimath-sixteen-detached-") as directory:
        library = build_twelve_cut_checker(Path(directory))
        try:
            while cuts:
                cut = min(cuts)
                orbit = {image(cut, p) for p in action}
                if not orbit <= cuts:
                    raise ValueError("Light-line separators are not closed under square symmetries")
                cuts -= orbit
                orbits += 1
                *detached, _ = remaining_components(neighbors, cut)
                for target in detached:
                    if library.easy_cut(target, cut, adjacency):
                        native += 1
                        continue
                    held = cache_db.verify(
                        "certificate", f"pebbling/square/sixteen-detached/{cut:x}/{target:x}",
                        {"edges": LEMKE[0], "cut": cut, "target": target},
                        lambda: certify_reserved_cut(target, cut, neighbors, DELETIONS + 1),
                        validate=lambda value: isinstance(value, int) and value >= 0,
                        files=files, configuration={"deletions": DELETIONS}, assumptions=[], complete=True,
                    )
                    exact += 1
                    hard += held > 0
                    profiles += held
                if orbits % 300 == 0:
                    print(f"Checked {orbits} cut orbits, {native} native and {exact} remaining targets, "
                          f"{hard} profiled cuts, {profiles} profiles, {monotonic() - start:.2f}s.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    if orbits != 4158 or native + exact != 4286:
        raise ValueError("The detached target orbit census differs from the checked cuts")
    result = {"orbits": orbits, "native": native, "remaining": exact, "profiled": hard, "profiles": profiles}
    print(f"Verified detached targets of sixteen-hole light-line cuts {result} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return result


if __name__ == "__main__":
    verify_sixteen_detached()
