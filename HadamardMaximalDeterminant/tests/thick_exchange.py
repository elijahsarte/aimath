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
            best, feet = max((evaluate(p), p) for p in candidates(n-k, k))
            if best:
                last[k] = n
            if n <= 32:
                brute = 0
                for p in partitions(n-k, k):
                    value = evaluate(p)
                    brute = max(brute, value)
                    checked += 1
                    if n <= 16:
                        d, e = direct([((1,), (m,)) for m in p], thick=True)
                        assert value == max(0, 4*d-e)
                assert best == brute, (n, k)
            if n == 23:
                print(k, best, feet if best else None)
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
