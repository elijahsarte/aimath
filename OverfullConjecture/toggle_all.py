"""Sharp additive toggle budget for w,b >= 4 and C >= 2."""

from itertools import product
from math import isqrt

from toggle_balance import intervals, rows


def totals(c, w, b):
    if c < 2 or min(w, b) < 4:
        raise ValueError("requires C >= 2 and w,b >= 4")
    return (c+1)*w - 2*c, (c+1)*b - min(2*c, 2*w*b)


def minimum_budget(c, w, b):
    """Minimum J before rounding to an even number."""
    x, y = totals(c, w, b)
    q, r = divmod(x, w)
    full = max(x+y-2*(w+b)+2, x+y+(w-1)*c-w*w)

    # The bonus min(a,r) has increments in {0,1}.
    a = min(w, (q+c+1)//2)
    shore = (c+1)*b - 3*c + a*(q+c-a) + min(a, r)
    return max(full, shore)


def shore_window(c, w, loss):
    """Exact inclusive range within nonnegative integral loss of the peak."""
    q, r = divmod((c+1)*w-2*c, w)
    s = q+c
    k = min(w, (s+1)//2)
    target = k*(s-k)+min(k, r)-loss
    lo, hi = 0, w
    # F is the minimum of two parabolas. Both must clear target.
    for slope, bonus in ((s+1, 0), (s, r)):
        radius = isqrt(slope*slope+4*(bonus-target))
        lo = max(lo, (slope-radius+1)//2)
        hi = min(hi, (slope+radius)//2)
    return lo, hi


def weights(n, total):
    q, r = divmod(total, n)
    return [q]*(n-r) + [q+1]*r


def check(c, w, b, replay):
    budget = minimum_budget(c, w, b)
    x, y = totals(c, w, b)
    left, right = weights(w, x), weights(b, y)
    # Compute scores from actual sorted prefixes, independently of divmod.
    k = min(w, (left[0]+c+1)//2)
    scores = [sum(left[w-a:]) + a*(c-a) for a in range(w+1)]
    for a, value in enumerate(scores):
        distance = abs(a-k)
        assert scores[k]-value >= distance*(distance-1), (c, w, b, a)
    for loss in {0, 1, c, scores[k]-min(scores)}:
        lo, hi = shore_window(c, w, loss)
        assert list(range(lo, hi+1)) == [i for i, v in enumerate(scores)
                                         if scores[k]-v <= loss]
    assert min(left + right) >= 2
    # At j=0, negating the upper bound gives the required J offset.
    tight = False
    for a, d, lower, upper in rows(0, c, w, b):
        low = sum(left[:a]) + sum(right[:d])
        high = sum(left[w-a:]) + sum(right[b-d:])
        assert lower <= low <= high <= upper + budget, (c, w, b, a, d)
        tight |= high == upper + budget
    assert tight
    if replay:
        j = (budget+1)//2
        assert next(intervals(j-1, c, w, b), None) is None, (c, w, b)
        assert any(i == x and lo <= y <= hi
                   for i, lo, hi in intervals(j, c, w, b)), (c, w, b)


if __name__ == "__main__":
    cases = replays = 0
    for w, b in product(range(4, 17), repeat=2):
        for c in sorted(set(range(2, 32)) | {w*b-1, w*b, w*b+1, 10**12}):
            replay = max(w, b) <= 7 and c <= w*b+1
            check(c, w, b, replay)
            cases += 1
            replays += replay
    print(f"{cases} exact budget checks, {replays} interval replays")
