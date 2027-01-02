"""Enumerate optimal projected multisets and emit Lean attainment witnesses."""
from ast import literal_eval
from functools import cache
from pathlib import Path
import sys

from defects import ambient, certificate


def optima(points, support, target):
    k, a, b, good, base = certificate(points, support, target)
    tx, ty = target
    slack = a*tx + b*ty - (23-k)*good - k*base
    assert slack >= 0
    types = []
    for x, y in points:
        cost = int((x, y) not in support)
        excess = a*x + b*y - (base if cost else good)
        assert excess >= 0
        if excess <= slack:
            types.append((cost, excess, x, y))
    types.sort(reverse=True)

    @cache
    def solve(i, n, d, x, y):
        # Return the count and one witness as a tuple of nonzero runs.
        if n == 0:
            return int((d, x, y) == (0, 0, 0)), ()
        if i == len(types) or not 0 <= d <= n:
            return 0, ()
        cost, excess, u, v = types[i]
        if d and not cost:
            return 0, ()
        left = a*x + b*y - (n-d)*good - d*base
        cap = d if cost else n-d
        if excess:
            cap = min(cap, left//excess)
        count, witness = 0, ()
        for m in range(cap, -1, -1):
            ways, tail = solve(i+1, n-m, d-cost*m, x-u*m, y-v*m)
            if ways and not count:
                witness = (((m, (u, v)),) if m else ()) + tail
            count += ways
        return count, witness

    result = solve(0, 23, k, tx, ty)
    solve.cache_clear()
    return result


def render(source):
    lines = iter(source.split("def planes : List Plane := [")[1].splitlines()[1:])
    rows, counts = [], []
    for _ in range(29):
        name, desc = next(lines)[5:].split(" ", 1)
        case, ids = desc.split(", moments ")
        points, target = ambient(name, literal_eval(case), list(map(int, ids.split(" and "))))
        _, _, expected, support = literal_eval(next(lines).strip()[1:].split("\u27e9")[0])
        assert target == expected and set(support) <= set(points)
        count, runs = optima(points, support, target)
        assert count
        counts.append(count)
        rows.append("  " + str(list(runs)))
    return "def witnesses : List (List (Nat \u00d7 Int \u00d7 Int)) := [\n" + ",\n".join(rows) + "]", counts


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/Forest.lean"
    source = path.read_text("utf8")
    table, counts = render(source)
    if "--lean" in sys.argv:
        print(table)
    else:
        assert table in source
        notes = (Path(__file__).resolve().parents[1] / "RESEARCH_NINE_VERTEX.md").read_text("utf8")
        for label, values in (("forest", counts[:10]), ("path", counts[10:])):
            line = f"    {label:<9}" + " ".join(map(str, values))
            assert line in notes.splitlines()
            print(line)
