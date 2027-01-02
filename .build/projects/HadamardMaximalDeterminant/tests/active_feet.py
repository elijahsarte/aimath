"""Exact signed maxima by number of enlarged thick-spider feet."""
from functools import cache
from math import inf, prod

from thick_exchange import evaluate, partitions, signed_direct


def compact_score(feet):
    """Evaluate the reduced score using only d and t from compact_score in Lean."""
    k = len(feet)
    d = prod(25 + 4*m for m in feet)
    t = sum(m * (d // (25 + 4*m)) for m in feet)
    score, remainder = divmod((20 + 3*k)*d + (8 - 15*k)*t, 5)
    assert remainder == 0
    return score


def winner(k, r, x):
    assert k >= 5 and 1 <= r <= min(k, x)
    return (1,)*(k-r) + (2,)*(r-1) + (x-r+2,)


@cache
def coefficients(k, r):
    base = compact_score(winner(k, r, r))
    return base, compact_score(winner(k, r, r+1)) - base


def maximum(k, r, x):
    assert x >= r
    base, slope = coefficients(k, r)
    return base + (x-r)*slope


def cutoff(k, r):
    base, slope = coefficients(k, r)
    if slope >= 0:
        assert base > 0
        return inf
    return 0 if base <= 0 else r + (base-1)//(-slope)


def verify():
    expected = {
        5: [inf]*5,
        6: [inf, inf, 133, 37, 21, 15],
        7: [38, 19, 12, 9, 8, 7, 0],
        8: [8, 6, 5, 4] + [0]*4,
        9: [2, 2] + [0]*7,
        10: [0]*10,
    }
    checked = 0
    for k, limits in expected.items():
        for r, limit in enumerate(limits, 1):
            assert cutoff(k, r) == limit
            end = 150 if limit == inf else max(r, limit+1)
            # Check both sides of finite boundaries with full matrices.
            samples = {r, r+1}
            if 0 < limit < inf:
                samples.update((limit, limit+1))
            for x in samples:
                assert signed_direct(winner(k, r, x)) == maximum(k, r, x)
            for x in range(r, end+1):
                score = maximum(k, r, x)
                assert (score > 0) == (x <= limit)
                assert evaluate(winner(k, r, x)) == max(0, score)*5**x
                if r > 1:
                    assert score < maximum(k, r-1, x)
        for x in range(1, 13):
            for feet in partitions(k+x, k):
                r = k-feet.count(1)
                raw = signed_direct(feet)
                assert raw == compact_score(feet)
                best = maximum(k, r, x)
                assert raw <= best
                assert (raw == best) == (feet == winner(k, r, x))
                checked += 1
    print(checked, "signed partitions and all 45 cutoff cases passed")


if __name__ == "__main__":
    verify()
