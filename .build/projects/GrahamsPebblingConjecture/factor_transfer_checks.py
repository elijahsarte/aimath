"""Finite no-large-pile cases for every rooted Lemke factor demand."""

from itertools import product
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE, solver
from square_cut_search import square_geometry, square_symmetries
from square_paths import distances_from
from verify_python import Cache, HERE


def bounded_placements(order, cap, total):
    """Bounded compositions of the precise size needed at a factor root."""
    if order == 0:
        if total == 0:
            yield ()
        return
    for first in range(max(0, total - cap * (order - 1)), min(cap, total) + 1):
        for tail in bounded_placements(order - 1, cap, total - first):
            yield (first, *tail)


def check_factor_root(factor, root):
    distances = distances_from(factor, root)
    cost = 1 << max(distances)
    offset = 4 if cost == 4 else 0
    order = tuple(sorted((v for v in range(len(factor)) if v != root),
                         key=distances.__getitem__, reverse=True))
    parents = tuple(tuple(w for w in factor[v] if distances[w] + 1 == distances[v]) for v in order)
    trees = tuple(tuple(zip(order, parent, strict=True)) for parent in product(*parents))
    counts = []
    for demand in range(1, (len(factor) * (cost - 1) - offset) // cost + 1):
        exact = solver(factor, root, demand)
        cases = fallback = 0
        for state in bounded_placements(len(factor), cost - 1, cost * demand + offset):
            cases += 1
            for tree in trees:
                stock = list(state)
                for u, v in tree:
                    stock[v] += stock[u] // 2
                if stock[root] >= demand:
                    break
            else:
                if not exact(state):
                    raise ValueError(("Factor demand fails", root, demand, state))
                fallback += 1
        counts.append([demand, cases, fallback])
    return {"cost": cost, "offset": offset, "counts": counts}


def verify_factor_transfer():
    start = monotonic()
    factor, _ = square_geometry()
    permutations = square_symmetries(factor)
    roots = sorted({min((p[8 * r + r].bit_length() - 1) // 8 for p in permutations) for r in range(8)})
    names = ("square_cut_search.py", "square_paths.py", "finite_checks.py", "support_checks.py", "six_cut_checks.py")
    files = {name: HERE / name for name in names}
    files["factor routing"] = Path(__file__).resolve()
    cache_db = Cache()
    rows = {}
    for root in roots:
        def compute():
            return check_factor_root(factor, root)

        def valid(row):
            return (row["cost"], row["offset"]) in ((4, 4), (8, 0)) and all(
                cases > 0 and 0 <= fallback <= cases for _, cases, fallback in row["counts"])

        rows[root] = cache_db.verify("certificate", f"pebbling/lemke/factor-demands/{root}",
                                     {"edges": LEMKE[0], "root": root}, compute, validate=valid,
                                     files=files, assumptions=[], complete=True,
                                     configuration={"strip full-distance stacks": True})
        print(f"Factor root {root} verified {rows[root]} after {monotonic() - start:.2f}s.", flush=True)
    return rows


if __name__ == "__main__":
    verify_factor_transfer()
