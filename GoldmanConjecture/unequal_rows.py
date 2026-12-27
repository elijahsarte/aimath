"""Exact anisotropic reciprocal-root tests using a common integer scale."""
from itertools import combinations_with_replacement
from two_pole import bound


def symmetric(xs, n):
    e, h = ([1]+[0]*n for _ in range(2))
    for x in xs:
        for j in range(n, 0, -1):
            e[j] += x*e[j-1]
        for j in range(1, n+1):
            h[j] += x*h[j-1]
    return e, h


def check(xs, scale, p):
    gap = 2*p*scale-sum(xs)
    drift = scale-max(xs, default=0)
    stops = [1]*p
    if p >= 2 and gap > 0:
        for r in range(1, p):
            a = 1
            correction = r*(2*p+1-2*r)*scale
            while ((2*p-1)*scale-(a+r+1)*(gap+(a-1)*drift))*(2*p+a+1-r) > correction:
                a += 1
            stops[r] = a
    nmax = p+max(max(stops)+3, 2*p+4)
    e, h = symmetric(xs, nmax)
    first = all(e[p-k+1] <= scale**(p-k+1)*bound(p, k, p+1)
                for k in range(1, p+1))
    suffix = [symmetric(xs[i:], nmax) for i in range(len(xs)+1)]
    valid = finite = True
    for k in range(1, p+1):
        r = p-k
        previous = None
        for n in range(p+1, nmax+1):
            a = n-p
            row = sum(x*suffix[i+1][0][r]*suffix[i][1][a-1]
                      for i, x in enumerate(xs))
            direct = sum((-1)**(r-j)*e[j]*h[n-k-j] for j in range(r+1))
            assert row == direct
            if previous is not None:
                assert (a-1)*row <= (sum(xs)+(a-2)*(scale-drift))*previous
            valid &= row <= scale**(n-k)*bound(p, k, n)
            if a <= stops[r]:
                finite &= row <= scale**(n-k)*bound(p, k, n)
            if gap > 0 and a >= stops[r] and r:
                assert (sum(xs)+(a-1)*(scale-drift))*bound(p, k, n) <= (
                    a*scale*bound(p, k, n+1))
            previous = row
    assert (first and finite) == valid


if __name__ == "__main__":
    count = 0
    for d in range(1, 10):
        for xs in combinations_with_replacement(range(4), d):
            for p in range(1, 7):
                check(xs, 3, p)
                count += 1
    print(count, "unequal radius checks passed")
