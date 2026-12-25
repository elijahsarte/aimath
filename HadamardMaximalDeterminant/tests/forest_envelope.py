"""Exact determinant envelopes indexed by order and number of sunflowers."""
from bisect import bisect_left
from functools import cache

from forest import flowers, scan, tails
from row_compression import RECORD


def lower(points):
    """Keep both extreme abscissas even when the score coefficient is negative."""
    chain = []
    for a, b in sorted(set(points)):
        if chain and a == chain[-1][0]:
            continue
        while len(chain) >= 2:
            (x, y), (u, v) = chain[-2:]
            if (v-y)*(a-u) < (b-v)*(u-x):
                break
            chain.pop()
        chain.append((a, b))
    return tuple(chain)


@cache
def components(n):
    return lower((a, b) for _, a, b in flowers(n))


@cache
def hull(n, k):
    if k == 0:
        return lower((a, b) for _, a, b in tails(n))
    return lower((a*c, b*c+a*d)
                 for m in range(3, n-3*(k-1)+1)
                 for a, b in components(m)
                 for c, d in hull(n-m, k-1))


def exhaustive(n):
    for _, a, b in tails(n):
        yield 0, a, b
    blocks = {}
    for m in range(3, n+1):
        for key, a, b in flowers(m):
            blocks[key] = a
            for _, c, d in tails(n-m):
                yield 1, a*c, b*c+a*d
    tail_det = {t: a for m in range(n+1) for t, a, _ in tails(m)}
    for fs, t, score in scan(n):
        a = tail_det[t]
        for key in fs:
            a *= blocks[key]
        yield len(fs), a, 4*a-score


def pooled(n):
    rows = [hull(n, k) for k in range(n//3+1)]
    chain = lower(p for row in rows for p in row)
    x, y = rows[0][0]
    assert (x, y) == ((5+n)*5**(n-1), n*5**(n-1))
    for a, b in chain:
        if (a, b) not in rows[0]:
            assert 0 < a < x and x*b >= a*y
    return len(chain)


def verify(n=23):
    chains = [hull(n, k) for k in range(n//3+1)]
    missing = [set(chain) for chain in chains]
    counts = [0]*len(chains)
    for k, a, b in exhaustive(n):
        counts[k] += 1
        missing[k].discard((a, b))
        chain = chains[k]
        i = bisect_left(chain, (a,))
        assert i < len(chain)
        u, v = chain[i]
        if u == a:
            assert b >= v
        else:
            assert i > 0
            x, y = chain[i-1]
            assert (u-x)*b >= (u-a)*y+(a-x)*v
    assert not any(missing)
    if n == 23:
        assert counts == [1255, 141549, 991529, 1018586, 238301, 18703, 746, 18]
    print("hubs descriptions vertices maximum excess")
    for k, chain in enumerate(chains):
        top = max(4*a-b for a, b in chain)
        print(k, counts[k], len(chain), top, top-(RECORD >> 22)**2)


if __name__ == "__main__":
    assert [pooled(n) for n in range(1, 24)][-1] == 34
    verify()
