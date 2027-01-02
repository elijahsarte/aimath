"""Exact fractional column costs via matching primal and dual certificates."""
from ast import literal_eval
from fractions import Fraction
from itertools import combinations
from math import ceil, gcd, lcm
from pathlib import Path
import sys

from defects import ambient, certificate


def solve(points, support, target):
    x, y = target
    # Each nonvertical lower facet contains three affinely independent lifts.
    for (u, v), (s, t), (r, h) in combinations(points, 3):
        det = (s-u)*(h-v) - (t-v)*(r-u)
        if not det:
            continue
        j = Fraction((x-23*u)*(h-v) - (y-23*v)*(r-u), det)
        k = Fraction((s-u)*(y-23*v) - (t-v)*(x-23*u), det)
        i = 23-j-k
        if min(i, j, k) < 0:
            continue
        tri = ((u, v), (s, t), (r, h))
        f, g, w = (int(z not in support) for z in tri)
        a = (g-f)*(h-v) - (w-f)*(t-v)
        b = (w-f)*(s-u) - (g-f)*(r-u)
        c = det*f-a*u-b*v
        div = gcd(a, b, c, det) * (1 if det > 0 else -1)
        a, b, c, d = (n//div for n in (a, b, c, det))
        if any(a*p+b*q+c > d*((p, q) not in support) for p, q in points):
            continue
        den = lcm(i.denominator, j.denominator, k.denominator)
        runs = [(int(m*den), z) for m, z in zip((i, j, k), tri) if m]
        value = i*f+j*g+k*w
        assert d*value == a*x+b*y+23*c
        assert ceil(value) == certificate(points, support, target)[0]
        return value, f"  ⟨{a}, {b}, {c}, {d}, {den}, {runs}⟩"
    raise ValueError(target)


def render(source):
    lines = iter(source.split("def planes : List Plane := [")[1].splitlines()[1:])
    rows, values = [], []
    for _ in range(29):
        name, desc = next(lines)[5:].split(" ", 1)
        case, ids = desc.split(", moments ")
        points, target = ambient(name, literal_eval(case), list(map(int, ids.split(" and "))))
        _, _, expected, support = literal_eval(next(lines).strip()[1:].split("⟩")[0])
        assert target == expected and set(support) <= set(points)
        value, row = solve(points, support, target)
        values.append(value)
        rows.append(row)
    return "def prices : List Price := [\n" + ",\n".join(rows) + "]", values


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[4]
    source = (root / "HadamardMaximalDeterminant/Auxiliary/Bounds/Forest.lean").read_text("utf8")
    table, values = render(source)
    if "--lean" in sys.argv:
        sys.stdout.buffer.write((table+"\n").encode())
    else:
        assert table in source
        notes = (Path(__file__).resolve().parents[1] / "RESEARCH_NINE_VERTEX.md").read_text("utf8")
        for label, costs in (("forest", values[:10]), ("path", values[10:])):
            line = f"    {label:<9}" + " ".join(map(str, costs))
            print(line)
            assert line in notes.splitlines()
