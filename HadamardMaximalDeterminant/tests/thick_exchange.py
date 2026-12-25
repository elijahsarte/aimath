"""Positive thick-spider maxima for singleton bodies and clique feet."""
from functools import cache

from spiders import direct


def insert(d, e, r, t, w, m):
    a, b = 25+4*m, 5+m
    return (d*a, e*a+d*b, r*a+5*d*m, t*a+d*m,
            w*a+d*m+5*e*m+r*b-2*t*m)


def evaluate(parts):
    """Return the positive score or zero. Test B by foot/body insertion."""
    d, e, r, t, w = 1, 0, 0, 0, 0
    det = 1
    for m in parts:
        if det*(5+m) <= e*m:
            return 0
        d, e, r, t, w = insert(d, e, r, t, w, m)
        det = d+e+2*t-w
        if det <= 0:
            return 0
    return max(0, 4*det-e-r-2*t+w)*5**(sum(parts)-len(parts))


def candidates(total, k):
    if total == k:
        yield (1,)*k
    for active in range(1, min(k, total-k)+1):
        q, r = divmod(total-k, active)
        yield (1,)*(k-active)+(1+q,)*(active-r)+(2+q,)*r


def signed_direct(parts):
    """Remove the clique factor without clipping negative scores."""
    d, e = direct([((1,), (m,)) for m in parts], thick=True)
    value, remainder = divmod(4*d-e, 5**(sum(parts)-len(parts)))
    assert remainder == 0
    return value


@cache
def ray_coefficients(k):
    """Interpolate the signed reduced score from two full matrices."""
    def sample(m):
        return signed_direct((1,)*(k-1)+(m,))

    base = sample(1)
    return base, sample(2)-base


def optimum(n, k):
    """Unique sorted positive maximizer and score, or (None, 0)."""
    assert k >= 3 and n >= 2*k
    extra = n-2*k
    if k == 3:
        q, r = divmod(n-k, 3)
        feet = (q,)*(3-r)+(q+1,)*r
        a, b, c = feet
        score = 90625+9875*(a+b+c)+840*(a*b+b*c+c*a)+16*a*b*c
    elif k == 4:
        x = extra//2
        y = extra-x
        feet = (1, 1, 1+x, 1+y)
        score = 3512016+265756*extra+6496*x*y
        if extra == 3:
            feet, score = (1, 2, 2, 2), 4325508
    elif k <= 10:
        feet = (1,)*(k-1)+(1+extra,)
        base, slope = ray_coefficients(k)
        score = base+extra*slope
    else:
        return None, 0
    return (feet, score*5**extra) if score > 0 else (None, 0)


def partitions(total, k, lo=1):
    if k == 1:
        yield (total,)
        return
    for m in range(lo, total//k+1):
        for rest in partitions(total-m, k-1, m):
            yield (m,)+rest


def runner_up(n):
    """Second distinct multiset across all leg counts, for n >= 8."""
    assert n >= 8
    x, offset = divmod(n-5, 3)
    y = x+offset
    _, best = optimum(n, 3)
    return (x, y, x+2), best-(840+16*y)*5**(n-6)


def verify_ranking():
    for k in range(4, 10):
        a, b = ray_coefficients(k)
        c, d = ray_coefficients(k+1)
        assert 25*(a+2*b) > c and 25*b > d
    for n in range(6, 501):
        if n >= 8:
            second, value = runner_up(n)
            assert evaluate(second) == value > optimum(n, 4)[1]
        previous = None
        for k in range(3, min(10, n//2)+1):
            feet, value = optimum(n, k)
            if feet:
                assert evaluate(feet) == value
            if previous is not None:
                assert previous > value or previous == value == 0, (n, k)
            previous = value


def concentration_loss(parts):
    """Accumulate exact signed-score gains as the first foot absorbs excess."""
    j, *tail = parts
    loss = 0
    for n, i in enumerate(tail):
        if i > 1 and j > 1:
            d, e, r, t, w = 1, 0, 0, 0, 0
            for m in tail[n+1:] + [1]*n:
                d, e, r, t, w = insert(d, e, r, t, w, m)
            cost = 72*e+40*r+48*w-48*d-144*t
            assert cost > 0
            loss += (i-1)*(j-1)*cost
        j += i-1
    return loss


@cache
def split_cost(k):
    """Negative exchange slope with k-2 singleton feet."""
    d, e, r, t, w = 1, 0, 0, 0, 0
    for _ in range(k-2):
        d, e, r, t, w = insert(d, e, r, t, w, 1)
    return 72*e+40*r+48*w-48*d-144*t


def second_signed(k, extra):
    """Fixed-k runner-up, before clipping or restoring the clique factor."""
    assert k >= 5 and extra >= 2
    base, slope = ray_coefficients(k)
    return (1,)*(k-2)+(2, extra), base+extra*slope-(extra-1)*split_cost(k)


def verify_second():
    for k, limit in zip(range(5, 11), (None, None, 19, 6, 2, 0)):
        base, slope = ray_coefficients(k)
        cost = split_cost(k)
        assert cost > 0 and base > 0
        assert (None if slope >= cost else (base+cost-1)//(cost-slope)) == limit
        for extra in range(2, 101):
            feet, value = second_signed(k, extra)
            assert (value > 0) == (limit is None or extra <= limit)
            assert evaluate(feet) == max(value, 0)*5**extra


def verify_loss():
    checks = 0
    for k in range(5, 13):
        base, slope = ray_coefficients(k)
        for extra in range(9):
            for p in partitions(k+extra, k):
                gap = base+extra*slope-signed_direct(p)
                assert (gap == 0) == (p[-2] == 1)
                if p[-2] > 1:
                    feet, second = second_signed(k, extra)
                    assert gap >= (extra-1)*split_cost(k)
                    assert (base+extra*slope-gap == second) == (p == feet)
                for order in (p, p[::-1], p[::2]+p[1::2]):
                    assert concentration_loss(order) == gap, order
                checks += 1
    print("signed matrix comparisons", checks)


def verify():
    verify_second()
    verify_loss()
    verify_ranking()
    checked = 0
    last = {}
    for n in range(6, 101):
        podium = []
        for k in range(3, min(10, n//2)+1):
            feet, best = optimum(n, k)
            assert best == max(evaluate(p) for p in candidates(n-k, k))
            if best:
                last[k] = n
            if n <= 32:
                brute = 0
                for p in partitions(n-k, k):
                    value = evaluate(p)
                    if k >= 5 and p[-2] > 1:
                        second, raw = second_signed(k, n-2*k)
                        bound = max(0, raw)*5**(n-2*k)
                        assert value <= bound
                        if bound:
                            assert (value == bound) == (p == second)
                    podium.append((value, p))
                    if value and value == best:
                        assert p == feet, (n, k, p, feet)
                    brute = max(brute, value)
                    checked += 1
                    if n <= 16:
                        d, e = direct([((1,), (m,)) for m in p], thick=True)
                        assert value == max(0, 4*d-e)
                assert best == brute, (n, k)
            if n == 23:
                print(k, best, feet)
                if k == 3:
                    assert best == 308646392822265625
        if 8 <= n <= 32:
            podium.sort(reverse=True)
            second, value = runner_up(n)
            assert podium[1] == (value, second)
            assert podium[0][0] > value > podium[2][0]
    assert checked == 7839
    assert last == {3: 100, 4: 100, 5: 100, 6: 100, 7: 52, 8: 24, 9: 20, 10: 20}
    for k, n in last.items():
        assert evaluate((1,)*(k-1)+(n-2*k+1,)) > 0
        if k >= 7:
            assert all(evaluate(p) == 0 for p in candidates(n+1-k, k))
    print(checked, last)


if __name__ == "__main__":
    verify()
