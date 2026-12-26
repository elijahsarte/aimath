"""Classify the first clique unions crossing response one."""
from functools import cache
from fractions import Fraction

from shared_joins import joins
from windmill import pair


def frontier(prefix=(), s=Fraction(0)):
    # Nondecreasing sizes. Every proper prefix lies below the threshold.
    lo = prefix[-1] if prefix else 1
    hi = (5*(1-s)) // s + 1 if s else 6
    for j in range(lo, max(lo, hi)+1):
        p = prefix+(j,)
        t = s+Fraction(j, 5+j)
        if t > 1:
            yield p
        elif t == 1:
            yield p+(j,)
        else:
            yield from frontier(p, t)


@cache
def capacity(p):
    a, b = pair(p)
    assert b > a
    k = (5*a-1)//(b-a)
    for n in (k, k+1):
        c, d = pair((n,))
        assert (a*c > b*d) == (n == k)
    return k


def check(limit):
    count = 0
    for _, parts, h, w in joins(limit):
        if w >= 0:
            continue
        negative = [p for p in parts if pair(p)[0] < pair(p)[1]]
        core, = negative
        n = sum(map(sum, parts))-sum(core)
        assert n <= capacity(core)
        # Even after the best possible further clique extension.
        assert n + (5*h-1)//(-w) <= capacity(core)
        count += 1
    return count


if __name__ == "__main__":
    candidates = list(frontier())
    assert len(candidates) == 81
    for p in candidates:
        a, b = pair(p)
        assert Fraction(b, a) == sum(Fraction(j, 5+j) for j in p)
        assert 186*(b-a) >= a
    best = max(map(capacity, candidates))
    assert best == 929
    assert [p for p in candidates if capacity(p) == best] == [(1, 26)]
    # Only the winning prefix needs expansion to find the runner-up.
    # Larger last entries start at 27. Any extra entry costs >= 1/6
    # in response, hence leaves capacity at most 29.
    others = [p for p in candidates if p != (1, 26)] + [(1, 27)]
    assert max(map(capacity, others)) == capacity((2, 13)) == 629
    print(len(candidates), best, check(19))
