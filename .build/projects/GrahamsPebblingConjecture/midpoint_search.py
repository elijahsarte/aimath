"""Exact support enumeration with discounted midpoint bounds."""

import argparse
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_uint8, c_uint16, c_uint32, c_uint64, c_void_p
from os import name as platform
from pathlib import Path
import subprocess
import tempfile
from time import monotonic

from apex_packets import discounted_plan
from finite_checks import LEMKE, solver
from geodesic_demands import geodesic_move_plan, replay_plan
from plan_requirements import PlanPool
from square_paths import (MASS, ORDER, distances_from, path_price, paths_to_root, square_action,
                          verify_square_paths, via_two_edges)
from verify_python import Cache, HERE


CALLBACK = CFUNCTYPE(c_int, POINTER(c_uint8))


def build(output):
    pin = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    flags = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-shared"]
    if platform != "nt":
        flags.append("-fPIC")
    subprocess.run(["elan", "run", pin, "leanc", *flags, "-o", str(output), str(HERE / "midpoint_search.c")],
                   check=True)
    library = CDLL(str(output))
    library.midpoint_workspace_size.argtypes = ()
    library.midpoint_workspace_size.restype = c_uint64
    library.midpoint_slice.argtypes = (c_int, c_int, c_int, c_int, c_int, POINTER(c_uint8), POINTER(c_uint8),
                                      POINTER(c_uint64), POINTER(c_uint16), POINTER(c_uint32), POINTER(c_int),
                                      c_int, POINTER(c_uint64), CALLBACK, c_void_p)
    library.midpoint_slice.restype = c_int
    return library


def check_root(library, adjacency, action, distance, root, support):
    height = distance[root]
    depth = max(height)
    limit = 1 << depth
    caps = tuple((1 << d) - 1 for d in height)
    weights = tuple(1 << (depth - d) for d in height)
    paths = paths_to_root(adjacency, height, root)
    longest = tuple(path for v, d in enumerate(height) if d == depth for path in paths(v))
    shallow = tuple(path for v, d in enumerate(height) if 0 < d < depth for path in paths(v))
    order = tuple(sorted((v for v in range(ORDER) if caps[v]), key=caps.__getitem__, reverse=True))
    stabilizer = tuple(p for p in action if p[root] == root)
    followers = []
    for v in order:
        followers.append(sum(1 << u for u in {p[v] for p in stabilizer if p[v] != v}))
        stabilizer = tuple(p for p in stabilizer if p[v] == v)

    stride = (len(longest) + 15) & ~15
    prices = (c_uint16 * (ORDER * ORDER * stride))()
    averages = (c_uint32 * (ORDER * ORDER))()
    for v in order:
        for count in range(1, caps[v] + 1):
            row = v * ORDER + count
            gains = tuple(path_price(count, distance[v], path, weights) for path in longest)
            prices[row * stride:row * stride + len(gains)] = gains
            averages[row] = sum(gains)

    pool = PlanPool(adjacency, root)
    failed = []
    exact = solver(adjacency, root, 1)

    @CALLBACK
    def replay(placement):
        try:
            stock = tuple(placement[v] for v in range(ORDER))
            assigned = tuple((v, q) for v, q in enumerate(stock) if q)
            if sum(stock) != MASS or len(assigned) != support:
                raise ValueError(("Native search returned a placement outside the slice", root, stock))
            if via_two_edges(assigned, adjacency, distance, root):
                return 1
            moves = pool.find(stock)
            if moves is None:
                moves = discounted_plan(adjacency, distance, root, stock)
            if moves is None:
                moves = geodesic_move_plan(adjacency, distance, root, stock)
            if moves is not None:
                replay_plan(adjacency, root, stock, moves)
                pool.add(moves)
                return 1
            if any(sum(path_price(q, distance[v], path, weights) for v, q in assigned) >= limit
                   for path in shallow) or exact(stock):
                return 1
            raise ValueError(("Unresolved placement in midpoint search", root, assigned))
        except BaseException as problem:
            failed.append(problem)
            return 0

    out = (c_uint64 * 4)()
    flattened = (c_int * (ORDER * ORDER))(*(d for row in distance for d in row))
    workspace = (c_uint64 * ((library.midpoint_workspace_size() + 7) // 8))()
    covered = library.midpoint_slice(len(order), support, limit, len(longest), stride,
                                     (c_uint8 * len(order))(*order), (c_uint8 * ORDER)(*caps),
                                     (c_uint64 * len(order))(*followers), prices, averages,
                                     flattened, root, out, replay, workspace)
    if failed:
        raise failed[0]
    if not covered:
        raise ValueError(("Midpoint enumeration stopped", root, support))
    return list(out)


def verify_midpoint_support(support, selected_root=None):
    if not 1 <= support <= MASS:
        raise ValueError("Support is outside the square")
    start = monotonic()
    adjacency, representatives, action = square_action()
    distance = tuple(distances_from(adjacency, v) for v in range(ORDER))
    roots = representatives if selected_root is None else (selected_root,)
    names = ("midpoint_search.c", "square_paths.py", "square_cut_search.py", "finite_checks.py", "six_cut_checks.py",
             "support_checks.py", "apex_packets.py", "geodesic_demands.py", "plan_requirements.py", "lean-toolchain")
    files = {name: HERE / name for name in names}
    files["midpoint search"] = Path(__file__).resolve()
    cache_db = Cache()
    results = {}
    with tempfile.TemporaryDirectory(prefix="aimath-midpoints-") as directory:
        ext = ".dll" if platform == "nt" else ".so"
        library = build(Path(directory) / ("search" + ext))
        try:
            for root in roots:
                if max(distance[root]) < 6:
                    results[root] = verify_square_paths(support, root)[root]
                    continue

                def compute():
                    return check_root(library, adjacency, action, distance, root, support)

                def valid(row):
                    return len(row) == 4 and min(row) >= 0 and row[0] >= sum(row[1:])

                row = cache_db.verify("certificate", f"pebbling/square/midpoint/{support}/root/{root}",
                                      {"edges": LEMKE[0], "root": root, "support": support, "mass": MASS},
                                      compute, validate=valid, files=files, assumptions=[], complete=True,
                                      configuration={"one discounted packet per donor": True})
                results[root] = row
                print(f"Midpoint support {support}, root {divmod(root, 8)}, {row} "
                      f"in {monotonic() - start:.2f}s.", flush=True)
        finally:
            if platform == "nt":
                from _ctypes import FreeLibrary
                FreeLibrary(library._handle)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support", type=int)
    parser.add_argument("--root", type=int, choices=range(ORDER))
    args = parser.parse_args()
    verify_midpoint_support(args.support, args.root)
