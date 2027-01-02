"""Exact two-moment separation for the residual forest and path cases."""
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

import forest
import path_blocks


def separator(equations):
    """Find a strict separator in any coordinate plane, or prove none exists."""
    gaps = [[23*x-r[-1] for x in r[:-1]] for r in equations]
    for i, j in combinations(range(1, len(gaps)), 2):
        points = set(zip(gaps[i], gaps[j], strict=True))
        # Normalize the first coefficient to +/-1. Each constraint bounds
        # the second coefficient by an open rational half-line.
        for a in (1, -1):
            lo = hi = None
            for x, y in points:
                if y == 0:
                    if a*x <= 0:
                        break
                elif y > 0:
                    if lo is None or -a*x*lo[1] > y*lo[0]:
                        lo = -a*x, y
                elif hi is None or a*x*hi[1] < -y*hi[0]:
                    hi = a*x, -y
            else:
                assert lo and hi  # each moment passes the interval test
                if lo[0]*hi[1] >= hi[0]*lo[1]:
                    continue
                # Primitive endpoints and their mediant give small integers.
                u, v = (tuple(t//gcd(*r) for t in r) for r in (lo, hi))
                b, d = u[0]+v[0], u[1]+v[1]
                assert all(a*d*x+b*y > 0 for x, y in points)
                return i, j, a*d, b
    return None


def render(name, data):
    lines = []
    for case, equations in data:
        witness = separator(equations)
        if witness is None:
            continue
        i, j, a, b = witness
        *pairs, target = zip(equations[i], equations[j], strict=True)
        values = sorted(set(pairs))
        lines.append(f"  -- {name} {case}, moments {i} and {j}\n"
                     f"  ⟨{a}, {b}, {target}, {values}⟩")
    return lines


def collect(module):
    data = []
    for case in module.scan():
        score = case[-1]
        if score > (forest.RECORD >> 22)**2 and isqrt(score)**2 == score:
            module.audit(*case, capture=lambda eq: data.append((case, eq)))
    return data


def table(forests, paths):
    f = render("forest", forests)
    p = render("path", paths)
    assert (len(forests), len(paths), len(f), len(p)) == (15, 22, 10, 19)
    return "def planes : List Plane := [\n" + ",\n".join(f+p) + "]"


if __name__ == "__main__":
    import sys
    result = table(collect(forest), collect(path_blocks))
    if "--lean" in sys.argv:
        print(result)
    else:
        source = Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/Forest.lean"
        assert result in source.read_text(encoding="utf-8")
        print("Verified 10/15 forest and 19/22 path separators against Lean")
