"""Shared clique blow-up of P4 with extra disjoint cliques."""
from functools import cache
from itertools import combinations

from forest import tails
from shared_roots import audit, matrix


def path_pair(p):
    a, b, c, d = p
    h = 25*(5+a+b)*(5+c+d)-b*c*(5+a)*(5+d)
    k = (25*((a+b)*(5+c+d)+(c+d)*(5+a+b))
         - b*c*(a*(5+d)+d*(5+a)+50))
    scale = 5**(sum(p)-4)
    return scale*h, scale*k


@cache
def modules(n):
    result = []
    for s in range(4, n+1):
        for i, j, l in combinations(range(1, s), 3):
            p = i, j-i, l-j, s-l
            if p > p[::-1]:
                continue
            h, k = path_pair(p)
            if h > 0:
                for rest, a, b in tails(n-s):
                    result.append(((p, rest), h*a, k*a+h*b))
    return result


@cache
def direct_pair(shared):
    # All proper prefixes of a positive path are positive definite.
    from overlap import determinant
    p, rest = shared
    sizes = p+rest
    q = [[5*(i == j)+v*(i == j or (max(i, j) < 4 and abs(i-j) == 1))
          for j, v in enumerate(sizes)] for i in range(len(sizes))]
    factor = 5**(sum(sizes)-len(sizes))
    bordered = [row+[1] for row in q]+[list(sizes)+[0]]
    return factor*determinant(q), -factor*determinant(bordered)


def build(k, m, left, right, shared, tail, gap):
    p, rest = shared
    g, sizes = matrix(k, m, left, right, p+rest, tail, gap)
    start = len(g)-sum(p)-sum(rest)
    for a, b in zip(p, p[1:]):
        for i in range(start, start+a):
            for j in range(start+a, start+a+b):
                g[i][j] = g[j][i] = 3
        start += a
    return g, sizes


if __name__ == "__main__":
    for n in range(4, 20):
        for shared, h, k in modules(n):
            assert direct_pair(shared) == (h, k)
    for gap in (0, 1):
        print(gap, audit(gap, modules=modules, module_pair=direct_pair, build=build), flush=True)

