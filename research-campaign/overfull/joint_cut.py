"""OpenAI Codex. Optimize a positive sum of orbit-cut demands over one pairing."""
from functools import cache
from itertools import combinations, product
from math import inf
from orbit_cut import demand


def joint(edges, cuts):
    # A cut is (inside rows, X bits, Y bits, frozen contribution, weight).
    n = len(edges)
    crossings = {(i, j): tuple(int((x in side) != (y in side))
                                for side, *_ in cuts)
                 for i, (x, d) in enumerate(edges)
                 for j, (y, e) in enumerate(edges)
                 if i < j and x != y and d != e}
    best = inf
    for signs in product((1, -1), repeat=len(cuts)):
        base = sum(w*(sum(x)+sum(y)+f+(1-a)*x.count(0))
                   for a, (_, x, y, f, w) in zip(signs, cuts))
        costs = {ij: sum(a*b*w for a, b, (*_, w) in zip(signs, hits, cuts))
                 for ij, hits in crossings.items()}

        @cache
        def solve(mask):
            if not mask:
                return 0
            i = (mask & -mask).bit_length()-1
            rest = mask ^ (1 << i)
            return min((v + solve(rest ^ (1 << j)) for j in range(i+1, n)
                        if rest >> j & 1 and (v := costs.get((i, j))) is not None),
                       default=inf)
        best = min(best, base + solve((1 << n)-1))
    return best


def brute(edges, cuts, pairs=()):
    if not edges:
        return sum(w*demand(x, y, sum((a in side) != (b in side) for a, b in pairs), f)
                   for side, x, y, f, w in cuts)
    (a, d), *rest = edges
    return min((brute(rest[:k]+rest[k+1:], cuts, pairs+((a, b),))
                for k, (b, e) in enumerate(rest) if a != b and d != e), default=inf)


if __name__ == '__main__':
    tested = strict = 0
    for m in [2, 3]:
        for edges in combinations(product(range(4), range(3)), 2*m):
            cuts = [({0, 1}, [0]*m, [1], 0, 1), ({0, 2}, [0]*m, [0], 1, 2)]
            value = joint(edges, cuts)
            assert value == brute(edges, cuts)
            strict += value > sum(joint(edges, [c]) for c in cuts)
            tested += 1
    print(tested, strict)
