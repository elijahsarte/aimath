"""Minimum unsupported columns in each two-moment relaxation."""
from ast import literal_eval
from itertools import combinations, product
from pathlib import Path
import sys

from layouts import layout


def ambient(name, case, ids):
    adj, pairs = layout("path_blocks" if name == "path" else name, case, ids)
    groups = sorted({tuple(g) for pair in pairs for g in pair})
    points = set()
    for values in product(*(range(-len(g), len(g)+1, 2) for g in groups)):
        sums = dict(zip(groups, values))
        points.add(tuple(sums[tuple(a)] * sums[tuple(b)] for a, b in pairs))
    target = (24*len(set(a) & set(b)) - len(a)*len(b)
              + 4*sum(len(set(adj[i]) & set(b)) for i in a) for a, b in pairs)
    return sorted(points), tuple(target)


def certificate(points, support, target):
    # At a change of minimizer two scores agree. Include coordinate axes
    # for degeneracies.
    directions = {(1, 0), (0, 1)}
    for cloud in (points, support):
        directions.update((y-v, u-x) for (x, y), (u, v) in combinations(cloud, 2))
    best = None
    for a, b in sorted(directions):
        for sign in (1, -1):
            def score(z):
                return sign * (a*z[0] + b*z[1])
            good = min(map(score, support))
            base = min(map(score, points))
            deficit = 23*good - score(target)
            if deficit > 0:
                assert good > base
                bound = (deficit + good-base-1)//(good-base)
                candidate = (bound, sign*a, sign*b, good, base)
                best = max(best, candidate) if best else candidate
    assert best
    return best


def minimum(points, support, target):
    costs = {(0, 0): 0}
    limits = [(min(axis), max(axis)) for axis in zip(*points)]
    for remaining in reversed(range(23)):
        (lx, hx), (ly, hy) = [(t-remaining*hi, t-remaining*lo)
                              for t, (lo, hi) in zip(target, limits)]
        new = {}
        for (x, y), cost in costs.items():
            for u, v in points:
                if lx <= x+u <= hx and ly <= y+v <= hy:
                    key = x+u, y+v
                    new[key] = min(new.get(key, 24), cost + ((u, v) not in support))
        costs = new
    return costs[target]


def render(source):
    lines = iter(source.split("def planes : List Plane := [")[1].splitlines()[1:])
    rows, results = [], []
    for _ in range(29):
        name, desc = next(lines)[5:].split(" ", 1)
        case, ids = desc.split(", moments ")
        points, expected = ambient(name, literal_eval(case), list(map(int, ids.split(" and "))))
        _, _, target, support = literal_eval(next(lines).strip()[1:].split("\u27e9")[0])
        assert target == expected
        assert set(support) <= set(points)
        k, a, b, good, base = certificate(points, support, target)
        exact = minimum(points, support, target)
        assert 1 <= k == exact
        results.append((k, exact))
        rows.append(f"  \u27e8{a}, {b}, {good}, {base}, {k}, {points}\u27e9")
    return "def budgets : List Budget := [\n" + ",\n".join(rows) + "]", results


if __name__ == "__main__":
    source = (Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/Forest.lean").read_text("utf8")
    table, results = render(source)
    if "--lean" in sys.argv:
        sys.stdout.buffer.write((table + "\n").encode())
    else:
        print(results)
        assert table in source
