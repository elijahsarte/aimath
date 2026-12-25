"""Disjoint unions of at least two sunflower components and arbitrary cliques."""
from functools import cache
from fractions import Fraction
from math import isqrt, lcm

from cliques import partitions
from row_compression import RECORD
from overlap import bordered, determinant
from windmill import choices, pair


@cache
def flowers(n):
    for_size = []
    for k in range(1, n-1):
        for p in partitions(n-k, n-k):
            if len(p) < 2:
                continue
            a, b = pair(p)
            h = 5*a + k*(a-b)
            if h > 0:
                factor = 5**(k-1)
                for_size.append(((k, p), factor*h, factor*(k*a+(5-k)*b)))
    return for_size


@cache
def tails(n):
    return [(t, *pair(t)) for t in partitions(n, n)]


def scan(n=23, fs=(), a=1, b=0):
    """Order by component size, then by (hub size, petal partition)."""
    if len(fs) >= 2:
        for t, c, d in tails(n):
            yield fs, t, (4*a-b)*c-a*d
    start = sum(fs[-1][1])+fs[-1][0] if fs else 3
    for m in range(start, (n if fs else n//2)+1):
        for f, c, d in flowers(m):
            if m == start and fs and f < fs[-1]:
                continue
            yield from scan(n-m, fs+(f,), a*c, b*c+a*d)


def gram(fs, t):
    labels = [(i, j) for i, (k, p) in enumerate(fs)
              for j, m in enumerate((k,)+p) for _ in range(m)]
    labels.extend((len(fs), j+1) for j, m in enumerate(t) for _ in range(m))
    return [[23 if a == b else
             3 if i == u and (j == v or not j or not v) else -1
             for b, (u, v) in enumerate(labels)]
            for a, (i, j) in enumerate(labels)]


@cache
def options(k, p, first):
    weights = [Fraction(1, 5+j) for j in p]
    r = Fraction(1)-sum(j*w for j, w in zip(p, weights))
    h = 5+k*r
    out = []
    for x in choices(p):
        v = sum(i*w for i, w in zip(x, weights))
        q = sum(i*i*w for i, w in zip(x, weights))
        for z in range(k%2 if first else -k, k+1, 2):
            w = z-k*v
            loss = q+2*z*v-k*v*v+r*w*w/h
            linear = v+r*w/h
            sums = (z,) if k else ()
            sums += tuple(sum(i for i, m in zip(x, p) if m == j)
                          for j in sorted(set(p)))
            out.append((loss, linear, sums, ((z,) if k else ()) + x))
    return out


def roots(fs, t, score, g):
    """Check every zero and the first profile against a full bordered Gram."""
    sizes = sum(((k,)+p for k, p in fs), ()) + t
    path = [()] * (len(fs)+1)
    checked = False
    det, _ = pair(t)
    for f in fs:
        det *= next(c for u, c, _ in flowers(f[0]+sum(f[1])) if u == f)
    blocks = [options(k, p, i == 0) for i, (k, p) in enumerate(fs+((0, t),))]
    scale = lcm(*(v.denominator for block in blocks for x, y, _, _ in block for v in (x, y)))
    layers = [[(int(x*scale), int(y*scale), s, raw) for x, y, s, raw in block] for block in blocks]

    def visit(i, x, y, sums):
        nonlocal checked
        for dx, dy, s, raw in layers[i]:
            path[i] = raw
            if i+1 == len(layers):
                zero = (x+dx)*score*scale == 5*det*(y+dy)**2
                if zero or not checked:
                    assert (bordered(g, sizes, sum(path, ())) == 0) == zero
                    checked = True
                if zero:
                    yield sums+s
            else:
                yield from visit(i+1, x+dx, y+dy, sums+s)

    yield from visit(0, -3*scale, 0, ())


def audit(fs, t, score, *, capture=None):
    g = gram(fs, t)
    assert determinant(g) == score*4**22
    rows = list(roots(fs, t, score, g))
    if not rows:
        return 0
    groups = []
    offset = 0
    for k, p in fs+((0, t),):
        if k:
            groups.append(range(offset, offset+k))
            offset += k
        for m in sorted(set(p)):
            groups.append([offset+r for j, x in enumerate(p) if x == m
                           for r in range(sum(p[:j]), sum(p[:j+1]))])
        offset += sum(p)
    equations = [[1]*len(rows)+[23]]
    assert sorted(a for group in groups for a in group) == list(range(23))
    for i, u in enumerate(groups):
        for j, v in enumerate(groups[:i+1]):
            target = sum(g[a][b] for a in u for b in v)
            vals = [s[i]*s[j] for s in rows]
            equations.append(vals + [target])
            if 23*min(vals) > target or 23*max(vals) < target:
                return 1
    certify(equations)
    if capture is not None:
        capture(equations)
    return 2


def certify(equations):
    """Track row operations, then check the witness against the original data."""
    basis = {}
    n = len(equations[0])
    for j, eq in enumerate(equations):
        v = [a % 101 for a in eq] + [int(i == j) for i in range(len(equations))]
        for i in range(n):
            if not v[i]:
                continue
            if i == n-1:
                check = [sum(a*b for a, b in zip(v[n:], col, strict=True)) % 101
                         for col in zip(*equations, strict=True)]
                assert check == [0]*(n-1) + [v[i]]
                return
            if i not in basis:
                inv = pow(v[i], -1, 101)
                basis[i] = [a*inv % 101 for a in v]
                break
            v = [(a-v[i]*b) % 101 for a, b in zip(v, basis[i], strict=True)]
    raise AssertionError("No modular obstruction")


def verify():
    counts = {}
    for fs, t, score in scan():
        row = counts.setdefault(len(fs), [0]*5)
        row[0] += 1
        if score > (RECORD >> 22)**2:
            row[1] += 1
            if isqrt(score)**2 == score:
                row[2+audit(fs, t, score)] += 1
    assert counts == {
        2: [991529, 113700, 18, 73, 8],
        3: [1018586, 205039, 20, 46, 6],
        4: [238301, 117261, 4, 8, 1],
        5: [18703, 13075, 1, 0, 0],
        6: [746, 520, 0, 0, 0],
        7: [18, 9, 0, 0, 0],
    }
    print("Hubs, configurations, above record, no roots, interval, modular")
    for k, row in sorted(counts.items()):
        print(k, *row)


if __name__ == "__main__":
    verify()
