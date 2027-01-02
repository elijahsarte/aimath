"""Exact strict separation of three Gram moments by Fourier-Motzkin elimination."""
from fractions import Fraction
from itertools import combinations

import separation


def interior(rows):
    """Solve u + v*t > 0. Return a strict interior rational or None."""
    lo = hi = None
    for u, v in rows:
        if v > 0:
            if lo is None or -u*lo.denominator > v*lo.numerator:
                lo = Fraction(-u, v)
        elif v < 0:
            if hi is None or u*hi.denominator < -v*hi.numerator:
                hi = Fraction(u, -v)
        elif u <= 0:
            return None
        if lo is not None and hi is not None and lo >= hi:
            return None
    if lo is None:
        return (0, 1) if hi is None else (hi.numerator-hi.denominator, hi.denominator)
    if hi is None:
        return lo.numerator+lo.denominator, lo.denominator
    return lo.numerator + hi.numerator, lo.denominator + hi.denominator


def project(points, a):
    for x, y, z in points:
        if z == 0:
            yield a*x, y
        elif z > 0:
            for u, v, w in points:
                if w < 0:
                    yield a*(z*u-w*x), z*v-w*y


def triple(equations):
    gaps = [[23*x-r[-1] for x in r[:-1]] for r in equations]
    for ids in combinations(range(1, len(gaps)), 3):
        points = sorted(set(zip(*(gaps[i] for i in ids), strict=True)))
        for a in (1, -1):
            slope = interior(project(points, a))
            if slope is None:
                continue
            b, d = slope
            c, e = interior((a*d*x+b*y, z) for x, y, z in points)
            assert all(a*d*e*x+b*e*y+c*z > 0 for x, y, z in points)
            return ids, (a*d*e, b*e, c)
    return None

def relation(equations):
    """Primitive integer elimination on profile rows, tracking the combination."""
    from math import gcd
    basis = {}
    n = len(equations[0])-1
    for i, row in enumerate(equations):
        v = row[:-1] + [int(i == j) for j in range(len(equations))]
        for j in range(n):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = v
                break
            w = basis[j]
            v = [w[j]*x-v[j]*y for x, y in zip(v, w, strict=True)]
            d = gcd(*v)
            v = [x//d for x in v]
        else:
            target = sum(a*r[-1] for a, r in zip(v[n:], equations, strict=True))
            if target:
                sign = -1 if target > 0 else 1
                return [(j, sign*a) for j, a in enumerate(v[n:]) if a and j]
    raise AssertionError("No affine obstruction")

def table(data):
    lines = []
    sizes = []
    ranges = []
    for name, case, equations in data:
        if separation.separator(equations):
            continue
        cut = triple(equations)
        terms = list(zip(*cut, strict=True)) if cut else relation(equations)
        ids, weights = zip(*terms, strict=True)
        *rows, target = zip(*(equations[i] for i in ids), strict=True)
        support = sorted(set(rows))

        def dot(row):
            return sum(a*x for a, x in zip(weights, row, strict=True))

        gaps = [23*dot(row) - dot(target) for row in support]
        assert min(gaps) > 0
        assert (min(gaps) == max(gaps)) == (cut is None)
        ranges.append((min(gaps), max(gaps)))
        sizes.append(len(ids))
        points = ",\n     ".join(str(list(row)) for row in support)
        lines.append(f"  -- {name} {case}, moments {ids}\n"
                     f"  ⟨{list(weights)},\n   {list(target)},\n   [{points}]⟩")
    assert sizes == [3, 3, 3, 3, 20, 3, 17, 32]
    return ranges, "def residual : List Cut := [\n" + ",\n".join(lines) + "]"


if __name__ == "__main__":
    from pathlib import Path
    data = [(module.__name__, case, eq)
            for module in (separation.forest, separation.path_blocks)
            for case, eq in separation.collect(module)]
    assert len(data) == 37
    source = Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/Forest.lean"
    ranges, certificates = table(data)
    lean = source.read_text(encoding="utf-8")
    assert certificates in lean
    import ast
    block = lean.split("def ranges : List (Int × Int) :=", 1)[1]
    assert ast.literal_eval(block.split("def Cut.gap", 1)[0].strip()) == ranges
    print("Verified five triple cuts and three affine obstructions against Lean")
