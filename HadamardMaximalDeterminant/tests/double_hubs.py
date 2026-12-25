"""Two branching cliques joined by a path, each carrying rooted cycle arms."""
from functools import cache
from math import isqrt

from connecting_paths import paths
from cycle_hubs import arms, bundles, matrix as hub_matrix, merge
from forest import tails
from overlap import determinant
from row_compression import RECORD


@cache
def hubs(n):
    result = []
    for count in range(2, (n-1)//4+1):
        for arms, m, state in bundles(n, count):
            # Use only the single step consuming all remaining vertices.
            first = hub_step(m, state)
            if first:
                result.append(((n, arms, m), first))
    return result


def hub_step(m, state):
    a, b, r, x, z = state
    h = (5+m)*a-m*r
    if h > 0:
        k = 5**(m-1)
        return k*h, k*((5+m)*b+m*(a-2*x-z)), k*m*a, k*m*(a-x), k*m*b


def scan(n):
    for i in range(9, n//2+1):
        for left, state in hubs(i):
            for path, spare, a, b, r, x, z in extensions(n-2*i, state):
                for j in range(i, i+spare+1):
                    for right, (c, f, s, y, w) in hubs(j):
                        if left > right or (left == right and path > path[::-1]):
                            continue
                        h = a*c-r*s
                        if h <= 0:
                            continue
                        v = b*c+f*a-s*z-r*w-2*x*y
                        for t, d, e in tails(i+spare-j):
                            yield left, path, right, t, (4*h-v)*d-h*e


def extensions(budget, state):
    yield (), budget, *state
    yield from paths(budget, *state)


def matrix(left, path, right, tail):
    n = left[0]+sum(path)+right[0]+sum(tail)
    g = [[-1]*n for _ in range(n)]
    start = 0
    prev = ()
    for size, arms, m in (left, *((k, (), k) for k in path), right,
                          *((k, (), k) for k in tail)):
        for i, row in enumerate(hub_matrix(arms, m, ()), start):
            g[i][start:start+size] = row
        root = range(start, start+m)
        for i in prev:
            for j in root:
                g[i][j] = g[j][i] = 3
        start += size
        prev = root if start < n-sum(tail) else ()
    return g


def three_hubs():
    # Equality in n >= 5*h+8 forces two end hubs and one central arm.
    (end, p), = hubs(9)
    (arm, q), = arms(4)
    a, b, *_ = hub_step(1, merge(p, merge(q, p)))
    score = 4*a-b
    g = [[-1]*23 for _ in range(23)]
    for start, group in [(0, end[1]), (9, (arm,)), (14, end[1])]:
        for i, row in enumerate(hub_matrix(group, 1, ()), start):
            g[i][start:start+len(row)] = row
    for j in (0, 14):
        g[9][j] = g[j][9] = 3
    assert determinant(g) == score << 44
    assert score == 436023647438635008 < (RECORD >> 22)**2


def verify():
    three_hubs()
    expected = [1, 8, 76, 559, 3672, 21191]
    for n in range(18, 24):
        totals = [0, 0, 0]
        for left, path, right, tail, score in scan(n):
            above = n == 23 and score > (RECORD >> 22)**2
            square = above and isqrt(score)**2 == score
            assert determinant(matrix(left, path, right, tail)) == score*4**(n-1)
            totals[0] += 1
            totals[1] += above
            totals[2] += square
        assert totals == [expected[n-18], 2129 if n == 23 else 0, 0], totals
        print(n, totals)


if __name__ == "__main__":
    verify()
