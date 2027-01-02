"""OpenAI Codex. Pairing-independent mobile cut bounds."""
from collections import Counter
from itertools import combinations, product
from orbit_cut import demand


def limits(left, right):
    def deficiency(side):
        n = len(side)
        delta = max((max(Counter(col).values()) for col in zip(*side)), default=0)
        return max(n % 2, 2*delta-n)
    return max(deficiency(left), deficiency(right)), min(len(left), len(right))


def splits(edges, inside):
    if not edges:
        return {0}
    (i, j), *rest = edges
    return {s + ((i in inside) != (r in inside))
            for k, (r, t) in enumerate(rest) if i != r and j != t
            for s in splits(rest[:k]+rest[k+1:], inside)}


if __name__ == '__main__':
    count = gap = 0
    for m in range(1, 6):
        for edges in combinations(product(range(4), range(3)), 2*m):
            inside = {0, 1}
            possible = splits(edges, inside)
            if not possible:
                continue
            lo, hi = limits([e for e in edges if e[0] in inside],
                            [e for e in edges if e[0] not in inside])
            assert possible == set(range(lo, hi+1, 2))
            gap += min(possible) > lo
            for z in range(m+1):
                x = [0]*z+[1]*(m-z)
                assert min(demand(x, [], s) for s in possible) >= min(
                    demand(x, [], lo), demand(x, [], hi))
                count += 1
    print(count, gap)
    from itertools import combinations_with_replacement
    checked = 0
    for m in range(1, 5):
        for edges in combinations_with_replacement(product(range(4), range(2)), 2*m):
            if any(max(Counter(col).values()) > m for col in zip(*edges)):
                continue
            for inside in [{0}, {0, 1}]:
                lo, hi = limits([e for e in edges if e[0] in inside],
                                [e for e in edges if e[0] not in inside])
                assert splits(edges, inside) == set(range(lo, hi+1, 2))
                checked += 1
    print(checked)
