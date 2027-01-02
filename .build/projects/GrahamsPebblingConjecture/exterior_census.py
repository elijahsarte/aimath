"""Exact rooted labeled exterior-transfer coverage, with independent subset search."""
from itertools import combinations, product
from math import comb
from collections import Counter
from functools import cache


def classify(k, ways, links):
    near = (1 << k)-1
    far = (1 << len(ways))-1

    def eligible(a, b):
        return all((w & a).bit_count() >= 2 for i, w in enumerate(ways) if b >> i & 1)

    @cache
    def depth(a, b):
        if eligible(a, b):
            return 0
        best = 100
        x = a
        while x:
            y = b
            while y:
                if all(w & x and (w & (a ^ x) or links[i] & (b ^ y))
                       for i, w in enumerate(ways) if y >> i & 1):
                    best = min(best, 1+depth(a ^ x, b ^ y))
                y = (y-1) & b
            x = (x-1) & a
        return best

    result = depth(near, far)
    # Each sole gateway must be deleted. Keep every far vertex that
    # still has two gateways after exactly those forced deletions.
    forced = 0
    for w in ways:
        if w.bit_count() == 1:
            forced |= w
    keep = near ^ forced
    core = sum(1 << i for i, w in enumerate(ways) if (w & keep).bit_count() >= 2)
    direct = all(w & keep or links[i] & core for i, w in enumerate(ways))
    if direct != (result <= 1):
        raise AssertionError((k, ways, links, direct, result))
    depth.cache_clear()
    return result


def census(n):
    totals = Counter()
    for k in range(n):
        m = n-1-k
        weight = comb(n-1, k) << comb(k, 2)
        edges = list(combinations(range(m), 2))
        totals[100] += weight * ((1 << (k*m))-((1 << k)-1)**m) * (1 << len(edges))
        for mask in range(1 << len(edges)):
            links = [0]*m
            for e, (i, j) in enumerate(edges):
                if mask >> e & 1:
                    links[i] |= 1 << j
                    links[j] |= 1 << i
            for ways in product(range(1, 1 << k), repeat=m):
                totals[classify(k, ways, links)] += weight
    if sum(totals.values()) != 1 << comb(n, 2):
        raise AssertionError(totals)
    return dict(sorted(totals.items()))


# (no deletion, one deletion stage, two stages, no certificate)
EXPECTED = [(1, 0, 0, 0), (1, 0, 0, 1), (2, 0, 0, 6), (14, 0, 0, 50),
            (216, 0, 0, 808), (7264, 960, 0, 24544), (508672, 147840, 0, 1440640),
            (72727040, 30670080, 1290240, 163748096)]
ALL = [(1, 1, 1), (1, 1, 1), (4, 1, 1), (26, 10, 10), (368, 106, 106),
       (10924, 2548, 2548), (676456, 136728, 207288)]


def verify():
    from pathlib import Path
    from subprocess import check_output, run
    from tempfile import TemporaryDirectory

    with TemporaryDirectory() as folder:
        binary = Path(folder) / 'all'
        run(['g++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror',
             str(Path(__file__).with_name('exterior_all.cpp')), '-o', str(binary)], check=True)
        rows = check_output([str(binary)], text=True).splitlines()
    if len(rows) != len(ALL):
        raise AssertionError(rows)
    for n, expected in enumerate(EXPECTED, 1):
        result = census(n)
        if result != {k: v for k, v in zip((0, 1, 2, 100), expected, strict=True) if v or k == 100}:
            raise AssertionError((n, result))
        if n <= len(ALL):
            actual = tuple(map(int, rows[n-1].split()))
            if actual != (n, *ALL[n-1], expected[0]+expected[1]):
                raise AssertionError(actual)
        print(n, result, flush=True)


if __name__ == '__main__':
    verify()
