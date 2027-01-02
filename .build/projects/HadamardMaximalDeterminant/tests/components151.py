"""Exhaust connected components and their unions at T=151."""
import re
from math import isqrt
from pathlib import Path

from boundary import check_loss, determinant
from order151 import profiles
from row_compression import RECORD


def canonical(rows):
    """Individualize unresolved color classes, skipping interchangeable twins."""
    def refine(cells):
        while True:
            masks = [sum(1 << i for i in cell) for cell in cells]
            parts = []
            for cell in cells:
                groups = {}
                for i in cell:
                    key = tuple((rows[i] & m).bit_count() for m in masks)
                    groups.setdefault(key, []).append(i)
                parts.extend(groups[k] for k in sorted(groups))
            if len(parts) == len(cells):
                break
            cells = parts
        for k, cell in enumerate(cells):
            i = cell[0]
            if any((rows[i] ^ rows[j]) & ~((1 << i) | (1 << j)) for j in cell):
                return min(refine(cells[:k]+[[j], [x for x in cell if x != j]]
                                  +cells[k+1:]) for j in cell)
        order = sum(cells, [])
        return tuple(sum(((rows[i] >> j) & 1) << k for k, j in enumerate(order))
                     for i in order)

    return refine([list(range(len(rows)))])


def minimum(n, e):
    if n == 0:
        return 0 if e == 0 else 1000
    d, r = divmod(2*e, n)
    return n*d*d+r*(2*d+1)


def components(caps, budget, *, adjacency=False):
    for n in range(1, 7):
        if adjacency:
            yield tuple((1 << n)-1-(1 << i) for i in range(n)), n*(n-1)//2, 0
            continue
        yield n, n*(n-1)//2, n*(n-1)**2, 0, 5**(n-1)*(5+n), n*5**(n-1)

    seen = set()

    def grow(rows, e, v, p):
        n = len(rows)
        rows = canonical(rows)
        if rows in seen:
            return
        seen.add(rows)
        if v+minimum(23-n, budget-e) <= caps[p]:
            if adjacency:
                yield rows, e, p
            else:
                yield n, e, v, p, determinant(rows, 0), -determinant(rows, 1)
        if p+1 == len(caps) or e == budget:
            return
        for mask in range(1, 1 << n):
            d = mask.bit_count()
            if e+d > budget:
                continue
            neighbors = [r for i, r in enumerate(rows) if mask >> i & 1]
            s = sum(r.bit_count() for r in neighbors)
            inside = sum((r & mask).bit_count() for r in neighbors)
            q = p+d*(d-1)//2+s-3*(inside//2)
            assert q > p
            w = v+d*d+d+2*s
            if q < len(caps) and w+2*(budget-e-d) <= caps[q]:
                yield from grow(tuple(r | ((mask >> i & 1) << n)
                                      for i, r in enumerate(rows))+(mask,), e+d, w, q)

    yield from grow((2, 5, 2), 2, 6, 1)


def scan(allowed, budget):
    caps = [max(v for v, q in allowed if q >= p)
            for p in range(1+max(q for _, q in allowed))]
    parts = sorted(set(components(caps, budget)), key=lambda part: part[1], reverse=True)
    # Process large edge counts first. The unique zero-edge part is implicit.
    first = [next(i for i, part in enumerate(parts) if part[1] <= e)
             for e in range(budget+1)]
    totals = set()

    def visit(start, n, e, v, p, a, b):
        if e == 0:
            if (v, p) in allowed:
                totals.add((v, p, (4*a-b)*6**n-a*(n*6**n//6)))
            return
        for i in range(max(start, first[e]), len(parts)-1):
            size, edges, squares, paths, c, d = parts[i]
            if size > n or edges > e or p+paths >= len(caps):
                continue
            if v+squares+minimum(n-size, e-edges) <= caps[p+paths]:
                visit(i, n-size, e-edges, v+squares, p+paths, a*c, b*c+a*d)

    visit(0, 23, budget, 0, 0, 1, 0)
    return len(parts), totals


def verify():
    # Regression against the earlier connected-order enumeration.
    count, old = scan(check_loss(), 15)
    threshold = (RECORD >> 22)**2
    assert len(old) == 226
    assert [t for t in old if t[2] > threshold] == [(44, 1, 440080790625000000)]

    count, totals = scan(profiles(), 16)
    assert (count, len(totals)) == (3069, 28539)
    assert len({(v, p) for v, p, _ in totals}) == 103
    above = sorted(z for _, _, z in totals if z > threshold)
    assert len(above) == len(set(above)) == 52
    assert all(isqrt(z)**2 < z for z in above)
    source = Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/Components151.lean"
    entries = re.findall(r"[(]([0-9]+), ([0-9]+)[)]", source.read_text(encoding="utf8"))
    assert [(int(z), int(r)) for z, r in entries] == [(z, isqrt(z)) for z in above]
    print("T=151: 3069 component signatures, 28539 triples, 52 above record, no square")


if __name__ == "__main__":
    verify()
