"""Positive thick-spider maxima for singleton bodies and clique feet."""
from spiders import direct


def evaluate(parts):
    """Return the positive score or zero. Test B by foot/body insertion."""
    d, e, r, t, w = 1, 0, 0, 0, 0
    det = 1
    for m in parts:
        if det*(5+m) <= e*m:
            return 0
        a, b = 25+4*m, 5+m
        d, e, r, t, w = (d*a, e*a+d*b, r*a+5*d*m, t*a+d*m,
                         w*a+d*m+5*e*m+r*b-2*t*m)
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
        # Recover the affine ray from two small positive-definite B tests.
        # At k=10 the second score is clipped, so use the signed slope.
        base = evaluate((1,)*k)
        slope = evaluate((1,)*(k-1)+(2,))//5-base if k < 10 else -343169039291246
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


def verify():
    checked = 0
    last = {}
    for n in range(6, 101):
        for k in range(3, min(10, n//2)+1):
            feet, best = optimum(n, k)
            assert best == max(evaluate(p) for p in candidates(n-k, k))
            if best:
                last[k] = n
            if n <= 32:
                brute = 0
                for p in partitions(n-k, k):
                    value = evaluate(p)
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
    assert checked == 7839
    assert last == {3: 100, 4: 100, 5: 100, 6: 100, 7: 52, 8: 24, 9: 20, 10: 20}
    for k, n in last.items():
        assert evaluate((1,)*(k-1)+(n-2*k+1,)) > 0
        if k >= 7:
            assert all(evaluate(p) == 0 for p in candidates(n+1-k, k))
    print(checked, last)


if __name__ == "__main__":
    verify()
