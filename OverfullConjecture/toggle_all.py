"""Sharp additive toggle budget for w,b >= 4 and C >= 2."""

from itertools import product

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

    # On each segment maximize slope*a - a² at a clipped integer vertex.
    def peak(left, right, slope, offset):
        a = min(right, max(left, slope//2))
        return offset + a*(slope-a)

    shore = (c+1)*b - 3*c + max(peak(0, r, q+c+1, 0),
                                peak(r, w, q+c, r))
    return max(full, shore)


def weights(n, total):
    q, r = divmod(total, n)
    return [q]*(n-r) + [q+1]*r


def check(c, w, b, replay):
    budget = minimum_budget(c, w, b)
    x, y = totals(c, w, b)
    left, right = weights(w, x), weights(b, y)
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
