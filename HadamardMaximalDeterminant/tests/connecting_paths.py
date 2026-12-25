"""Two clique-blown cycles linked by a path with nonempty interior."""
from functools import cache
from math import isqrt

from bridge import rooted
from cycles import matrix as cycle
from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD


@cache
def states(n):
    result = []
    for p, a, b, r, x in rooted(n):
        z, rem = divmod(r*b-x*x, a)
        assert not rem
        result.append((p, a, b, r, x, z))
    return result


def paths(left, a, b, r, x, z, path=()):
    for m in range(1, left+1):
        h = (5+m)*a-m*r
        if h <= 0:
            continue
        k = 5**(m-1)
        state = (k*h, k*((5+m)*b+m*(a-2*x-z)), k*m*a, k*m*(a-x), k*m*b)
        q = path+(m,)
        yield q, left-m, *state
        yield from paths(left-m, *state, q)


def scan(n=23):
    for i in range(4, (n-1)//2+1):
        for p, *state in states(i):
            for path, free, a, b, r, x, z in paths(n-2*i, *state):
                for j in range(i, i+free+1):
                    for q, c, f, s, y, w in states(j):
                        if i == j and (p > q or (p == q and path > path[::-1])):
                            continue
                        h = a*c-r*s
                        if h <= 0:
                            continue
                        core = 4*h-c*b+s*z-a*f+r*w+2*x*y
                        for t, d, e in tails(i+free-j):
                            yield p, path, q, t, core*d-h*e


def matrix(p, path, q, t):
    i, j = sum(p), sum(p)+sum(path)
    n = j+sum(q)+sum(t)
    g = [row+[-1]*(n-i) for row in cycle(p, ())]
    g.extend([[-1]*n for _ in range(j-i)])
    g.extend([-1]*j+row for row in cycle(q, t))
    start = i-p[-1]
    for m in path:
        for a in range(i, i+m):
            for b in range(start, a):
                g[a][b] = g[b][a] = 3
            g[a][a] = 23
        start, i = i, i+m
    for a in range(start, j):
        for b in range(j+sum(q)-q[-1], j+sum(q)):
            g[a][b] = g[b][a] = 3
    return g


def crosscheck(n=14):
    # Cut a composition into two oriented rooted rings and a path.
    # At this small order every such shifted matrix passes positivity.
    expected = set()
    for size in range(9, n+1):
        for bits in range(1 << (size-1)):
            cuts = [0]+[i for i in range(1, size) if bits >> (i-1) & 1]+[size]
            blocks = tuple(b-a for a, b in zip(cuts, cuts[1:]))
            for i in range(4, len(blocks)-4):
                for j in range(i+1, len(blocks)-3):
                    p, path, q = blocks[:i], blocks[i:j], blocks[j:]
                    if p[:-1] > p[-2::-1] or q[:-1] > q[-2::-1]:
                        continue
                    if (sum(p), p, path) > (sum(q), q, path[::-1]):
                        continue
                    for t, _, _ in tails(n-size):
                        expected.add((p, path, q, t))
    for p, path, q, t, score in scan(n):
        expected.remove((p, path, q, t))
        assert determinant(matrix(p, path, q, t)) == score*4**(n-1)
    assert not expected


def verify():
    crosscheck()
    counts = {}
    for p, path, q, t, score in scan():
        row = counts.setdefault(len(path), [0]*5)
        row[0] += 1
        if score > (RECORD >> 22)**2:
            row[1] += 1
            if isqrt(score)**2 == score:
                g = matrix(p, path, q, t)
                assert determinant(g) == score << 44
                row[2+check(g, score << 44)] += 1
    totals = [sum(col) for col in zip(*counts.values())]
    assert totals == [22203448, 1827308, 2, 6, 0]
    print("Interior blocks, positive shifted, above record, no columns, fixed product, modular")
    for length in sorted(counts):
        print(length, *counts[length])
    print("Total", *totals)


if __name__ == "__main__":
    verify()
