"""Sharp denominator degree for universal rational Goodman rows."""
from math import comb
from two_pole import bound


def cutoff(p):
    if p == 1:
        return 2
    lo, hi = p, 2*p
    while hi-lo > 1:
        mid = (lo+hi)//2
        if comb(mid, p) <= bound(p, 1, p+1):
            lo = mid
        else:
            hi = mid
    return lo


def hook(p, k, n, d):
    return comb(n-k-1, p-k)*comb(d+n-p-1, n-k)


if __name__ == "__main__":
    for p in range(1, 41):
        d = cutoff(p)
        assert comb(d+1, p) > bound(p, 1, p+1)
        for k in range(1, p+1):
            for n in range(p+1, 2*p+5):
                h = hook(p, k, n, d)
                assert h <= bound(p, k, n)
                if p <= 12:
                    # Coefficient of the truncated numerator over (1-z)^d.
                    row = sum((-1)**i*comb(d, i)*comb(d+n-k-i-1, n-k-i)
                              for i in range(p-k+1))
                    assert row == (-1)**(p-k)*h
    print("40 sharp degree cutoffs passed")

def check_radius(p, d, a, b):
    endpoints = (a**p*comb(d, p) <= b**p*bound(p, 1, p+1)
                 and a*d <= b*2*p)
    rows = all(a**(n-k)*hook(p, k, n, d) <= b**(n-k)*bound(p, k, n)
               for n in range(p+1, 2*p+6) for k in range(1, p+1))
    assert endpoints == rows


if __name__ == "__main__":
    for p in range(1, 16):
        for d in range(1, 5*p+1):
            for a in range(11):
                check_radius(p, d, a, 10)
            check_radius(p, d, min(d, 2*p), d)
    print("7200 pole radius checks passed")
