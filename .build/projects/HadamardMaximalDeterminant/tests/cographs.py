"""Positive-score reduction for all cographs via binary cotree nodes."""
from bisect import bisect_left

from forest import tails
from forest_envelope import lower


def certify(chain, a, b):
    """Return which inequality witnesses domination for every positive score."""
    x, y = chain[0]
    if a < x:
        assert x*b >= a*y
        return 0
    i = bisect_left(chain, (a,))
    assert i < len(chain)
    u, v = chain[i]
    if a == u:
        assert b >= v
        return 1
    x, y = chain[i-1]
    assert (u-x)*b >= (u-a)*y+(a-x)*v
    return 2


def check(n):
    chain = lower((a, b) for _, a, b in tails(n))
    counts = [0]*4
    for i in range(1, n//2+1):
        for p, a, b in tails(i):
            for q, d, e in tails(n-i):
                if 2*i == n and p > q:
                    continue
                h = a*d-b*e
                if h <= 0:
                    counts[3] += 1
                    continue
                k = b*d+a*e-2*b*e
                assert k > 0
                counts[certify(chain, h, k)] += 1
    return counts


if __name__ == "__main__":
    print("order below equal chord infeasible")
    for order in range(2, 31):
        print(order, *check(order))
