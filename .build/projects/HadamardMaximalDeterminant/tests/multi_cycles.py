"""At least two disjoint cycle blow-ups with arbitrary clique tails."""
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt

import cycles
from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD


@cache
def rings(size):
    return [(p, a, b) for p, left, a, b in cycles.components(size) if not left]


def scan(n=23, parts=(), a=1, b=0):
    if len(parts) >= 2:
        for t, c, d in tails(n):
            yield parts, t, (4*a-b)*c-a*d
    start = sum(parts[-1]) if parts else 4
    stop = n if parts else n//2
    for size in range(start, stop+1):
        for p, c, d in rings(size):
            if parts and size == start and p < parts[-1]:
                continue
            yield from scan(n-size, parts+(p,), a*c, b*c+a*d)


def matrix(parts, t):
    n = sum(map(sum, parts))+sum(t)
    g = [[-1]*n for _ in range(n)]
    offset = 0
    for block in [cycles.matrix(p, ()) for p in parts]+[cycles.matrix((), t)]:
        for i, row in enumerate(block):
            g[offset+i][offset:offset+len(row)] = row
        offset += len(block)
    return g


def crosscheck(n=14):
    # Enumerate compositions directly. Use the minimum over all traversals,
    # independently of the maximum-first convention of cycles.components.
    def key(p):
        return min(w[i:]+w[:i] for w in (p, p[::-1]) for i in range(len(p)))

    pool = set()
    for size in range(4, n-3):
        for bits in range(1 << (size-1)):
            cuts = [0]+[i for i in range(1, size) if bits >> (i-1) & 1]+[size]
            if len(cuts) >= 5:
                pool.add(key(tuple(b-a for a, b in zip(cuts, cuts[1:]))))
    expected = set()
    for k in range(2, n//4+1):
        eligible = sorted(p for p in pool if sum(p) <= n-4*(k-1))
        for parts in combinations_with_replacement(eligible, k):
            left = n-sum(map(sum, parts))
            if left >= 0:
                for t, _, _ in tails(left):
                    expected.add((parts, t))
    for parts, t, score in scan(n):
        expected.remove((tuple(sorted(map(key, parts))), t))
        assert determinant(matrix(parts, t)) == score*4**(n-1)
    assert not expected


def verify():
    crosscheck()
    counts = [0]*5
    for parts, t, score in scan():
        counts[0] += 1
        if score > (RECORD >> 22)**2:
            counts[1] += 1
            if isqrt(score)**2 == score:
                g = matrix(parts, t)
                assert determinant(g) == score << 44
                counts[2+check(g, score << 44)] += 1
    assert counts == [626237, 151273, 42, 90, 4]
    print("Positive shifted, above record, no columns, fixed product, modular")
    print(*counts)


if __name__ == "__main__":
    verify()
