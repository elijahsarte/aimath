"""Cross-check recursive exterior recognition using orders of target neighbors."""
from functools import cache
from itertools import combinations, combinations_with_replacement, groupby, permutations
from math import comb, factorial
from exterior_census import EXPECTED


@cache
def orders(k):
    return tuple(permutations(1 << i for i in range(k)))


def recognizes(k, ways, links):
    # A sole gateway cannot be first or second: no far vertex
    # can be present before the second gateway arrives.
    forced = 0
    for w in ways:
        if w.bit_count() == 1:
            forced |= w
    if forced == 0:
        return True
    if forced.bit_count()+2 > k:
        return False
    for order in orders(k):
        if (order[0] | order[1]) & forced:
            continue
        near = far = 0
        for bit in order:
            add = 0
            for i, w in enumerate(ways):
                if w & bit and (w & near or links[i] & far):
                    add |= 1 << i
            near |= bit
            far |= add
        if far == (1 << len(ways))-1:
            return True
    return False


def count(n):
    total = 0
    for k in range(n):
        m = n-1-k
        weight = comb(n-1, k) << comb(k, 2)
        edges = list(combinations(range(m), 2))
        # Order the masks to avoid permuting the far vertices.
        for ways in combinations_with_replacement(range(1, 1 << k), m):
            multiplicity = factorial(m)
            for _, group in groupby(ways):
                multiplicity //= factorial(len(list(group)))
            for mask in range(1 << len(edges)):
                links = [0]*m
                for e, (i, j) in enumerate(edges):
                    if mask >> e & 1:
                        links[i] |= 1 << j
                        links[j] |= 1 << i
                if recognizes(k, ways, links):
                    total += weight*multiplicity
    return total


if __name__ == '__main__':
    for n, expected in enumerate(EXPECTED, 1):
        total = count(n)
        if total != sum(expected[:3]):
            raise AssertionError((n, total, expected))
        print(n, total, flush=True)
