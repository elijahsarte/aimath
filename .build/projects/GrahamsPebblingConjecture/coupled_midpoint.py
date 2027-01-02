"""Check a support slice with a prescribed range of antipodal stocks."""

import argparse
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_uint8, c_uint16, c_uint32, c_uint64, c_void_p
from os import name as platform
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
from types import SimpleNamespace

from finite_checks import LEMKE
from midpoint_search import CALLBACK, check_root
from square_paths import MASS, ORDER, distances_from, path_price, paths_to_root, square_action
from verify_python import Cache, HERE


REPORT = CFUNCTYPE(None, c_int, POINTER(c_uint64))


def build(output):
    pin = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    flags = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-shared"]
    if platform != "nt":
        flags.append("-fPIC")
    subprocess.run(["elan", "run", pin, "leanc", *flags, "-o", str(output), str(HERE / "coupled_midpoint.c")],
                   check=True)
    library = CDLL(str(output))
    library.coupled_workspace_size.argtypes = ()
    library.coupled_workspace_size.restype = c_uint64
    library.coupled_midpoint_slice.argtypes = (
        c_int, c_int, c_int, c_int, c_int, POINTER(c_uint8), POINTER(c_uint8), POINTER(c_uint64),
        POINTER(c_uint16), POINTER(c_uint32), POINTER(c_int), c_int, POINTER(c_uint64), CALLBACK, c_void_p,
        POINTER(c_uint8), POINTER(c_uint32), POINTER(c_int), c_int, c_int, REPORT,
    )
    library.coupled_midpoint_slice.restype = c_int
    return library


def score_masks(scores):
    equal = [0] * MASS
    for i, score in enumerate(scores):
        if not 0 <= score < MASS:
            raise ValueError("A single capped donor reaches the root")
        equal[score] |= 1 << i
    at_least = [0] * MASS
    cumulative = 0
    for score in reversed(range(MASS)):
        cumulative |= equal[score]
        at_least[score] = cumulative
    needs = tuple((MASS - score, mask) for score, mask in enumerate(equal) if score and mask)
    return needs, at_least


def price_tables(adjacency, distance, root):
    height = distance[root]
    caps = tuple((1 << d) - 1 for d in height)
    order = tuple(sorted((v for v in range(ORDER) if caps[v]), key=caps.__getitem__, reverse=True))
    path = paths_to_root(adjacency, height, root)
    geodesics = [p for v in order for p in path(v)]
    groups = (
        tuple(p for p in geodesics if len(p) == 7 and p[0] // 8 == p[1] // 8),
        tuple(p for p in geodesics if len(p) == 7 and p[0] // 8 != p[1] // 8),
        tuple(p for p in geodesics if len(p) == 6),
        tuple(p for p in geodesics if len(p) == 5),
    )
    starts = [0]
    for group in groups:
        starts.append(starts[-1] + len(group))
    paths = sum(groups, ()) + tuple(p for p in geodesics if len(p) < 5)
    weight = tuple(1 << (6 - d) for d in height)
    prices = (c_uint32 * (4 * ORDER * ORDER))()
    masks = {}
    for v in order:
        for q in range(1, caps[v] + 1):
            row = tuple(path_price(q, distance[v], p, weight) for p in paths)
            masks[v, q] = score_masks(row)
            start = 4 * (v * ORDER + q)
            prices[start:start + 4] = [sum(row[a:b]) for a, b in zip(starts, starts[1:])]
    ceilings = (c_int * 4)(*(len(group) * bound for group, bound in zip(groups, (63, 63, 62, 60), strict=True)))

    # For each first stock, reduce the later stock below the first value that
    # supplies a solvable pair. Monotonicity permits integer binary search.
    pair_limits = (c_uint8 * (ORDER ** 3)).from_buffer_copy(bytes(caps) * (ORDER ** 2))
    for i, v in enumerate(order):
        for q in range(1, caps[v] + 1):
            needs = masks[v, q][0]
            start = (v * ORDER + q) * ORDER
            for w in order[i + 1:]:
                upper = caps[w]
                if not any(mask & masks[w, upper][1][need] for need, mask in needs):
                    continue
                low = 1
                while low < upper:
                    mid = (low + upper) // 2
                    if any(mask & masks[w, mid][1][need] for need, mask in needs):
                        upper = mid
                    else:
                        low = mid + 1
                pair_limits[start + w] = low - 1
    return pair_limits, prices, ceilings


def verify_antipodal_slice(support, root, least, most):
    if not 1 <= support < ORDER or not 0 <= least <= most < ORDER:
        raise ValueError("Invalid support or antipodal stock interval")
    adjacency, _, action = square_action()
    distance = tuple(distances_from(adjacency, v) for v in range(ORDER))
    if max(distance[root]) != 6 or distance[root].count(6) != 1:
        raise ValueError("This slice needs a unique antipode at distance six")

    def compute():
        started = monotonic()
        limits, prices, budgets = price_tables(adjacency, distance, root)

        @REPORT
        def report(stock, counts):
            print(f"Antipode stock {stock}, {list(counts[:4])}, {monotonic() - started:.2f}s.", flush=True)

        with TemporaryDirectory(prefix="aimath-coupled-midpoint-") as folder:
            suffix = ".dll" if platform == "nt" else ".so"
            library = build(Path(folder) / ("midpoints" + suffix))
            try:
                native = SimpleNamespace(
                    midpoint_workspace_size=library.coupled_workspace_size,
                    midpoint_slice=lambda *args: library.coupled_midpoint_slice(
                        *args, limits, prices, budgets, least, most, report),
                )
                return check_root(native, adjacency, action, distance, root, support)
            finally:
                if platform == "nt":
                    from _ctypes import FreeLibrary
                    FreeLibrary(library._handle)

    dependencies = ("coupled_midpoint.c", "midpoint_search.c", "midpoint_search.py", "square_paths.py",
                    "square_cut_search.py", "finite_checks.py", "six_cut_checks.py", "support_checks.py",
                    "apex_packets.py", "geodesic_demands.py", "plan_requirements.py", "lean-toolchain")
    files = {name: HERE / name for name in dependencies}
    result = Cache().verify(
        "certificate", f"pebbling/square/coupled-midpoint/{support}/{root}/{least}-{most}",
        {"edges": LEMKE[0], "support": support, "root": root, "least": least, "most": most},
        compute, validate=lambda row: len(row) == 4 and min(row) >= 0 and row[0] >= sum(row[1:]),
        files=files, configuration={"mass": MASS}, assumptions=[], complete=True,
    )
    row, column = divmod(root, 8)
    print(f"Support {support}, root ({row + 1}, {column + 1}), antipodal stocks {least}-{most} "
          f"verified {result}.", flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support", type=int)
    parser.add_argument("root", type=int, choices=range(ORDER))
    parser.add_argument("least", type=int)
    parser.add_argument("most", type=int)
    args = parser.parse_args()
    verify_antipodal_slice(args.support, args.root, args.least, args.most)
