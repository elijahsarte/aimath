"""Check every root and support slice covered by the averaged shortest-path bound."""

from collections import Counter
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE
from square_paths import MASS, distances_from, path_price, paths_to_root, square_graph
from verify_python import Cache, HERE


def mean_supports(adjacency, distance, root):
    height = distance[root]
    depth = max(height)
    weight = tuple(1 << (depth - d) for d in height)
    cap = tuple((1 << d) - 1 for d in height)
    geodesics = paths_to_root(adjacency, height, root)
    paths = tuple(path for v, d in enumerate(height) if d == depth for path in geodesics(v))
    budget = ((1 << depth) - 1) * len(paths)
    possible = {(0, 0): 0}
    for v in sorted(range(len(adjacency)), key=cap.__getitem__, reverse=True):
        prices = tuple(sum(path_price(q, distance[v], path, weight) for path in paths)
                       for q in range(cap[v] + 1))
        following = possible.copy()
        for (mass, support), price in possible.items():
            for q in range(1, min(MASS - mass, cap[v]) + 1):
                total = price + prices[q]
                cell = mass + q, support + 1
                if total < following.get(cell, budget + 1):
                    following[cell] = total
        possible = following
    return [n for n in range(5, 56) if (MASS, n) not in possible]


def verify_path_spectrum():
    start = monotonic()
    adjacency, roots = square_graph()
    distance = tuple(distances_from(adjacency, v) for v in range(len(adjacency)))
    cache_db = Cache()
    files = {"exact mass and support spectrum": Path(__file__).resolve(),
             "path scores and distances": HERE / "square_paths.py", "square graph": HERE / "square_cut_search.py",
             "factor graph": HERE / "finite_checks.py", "bit masks": HERE / "support_checks.py",
             "set-bit iteration": HERE / "six_cut_checks.py"}
    result = {}
    for root in roots:
        def compute():
            return mean_supports(adjacency, distance, root)

        def valid(supports):
            return all(n in range(5, 56) for n in supports) and supports == sorted(set(supports))

        result[root] = cache_db.verify("certificate", f"pebbling/square/path-spectrum/{root}",
                                       {"edges": LEMKE[0], "root": root, "mass": MASS}, compute,
                                       validate=valid, files=files, assumptions=[], complete=True,
                                       configuration={"supports": [5, 55]})
    counts = Counter(n for supports in result.values() for n in supports)
    print(f"Path averages certify {sum(counts.values())} root-orbit and support pairs, "
          f"with support counts {dict(sorted(counts.items()))}. Verification took {monotonic() - start:.2f}s.")
    return result


if __name__ == "__main__":
    verify_path_spectrum()
