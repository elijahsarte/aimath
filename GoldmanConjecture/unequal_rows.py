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


def cutoffs(xs, scale, p):
    gap = 2*p*scale-sum(xs)
    drift = scale-max(xs, default=0)
    stops = [1]*p
    if p >= 2 and gap > 0:
        # The first successful ratio stays successful. The next
        # column can only move that boundary to the left.
        hi = max(1, ((2*p-1)*scale+gap-1)//gap)
        for r in range(1, p):
            correction = r*(2*p+1-2*r)*scale
            lo = 1
            while lo < hi:
                a = (lo+hi)//2
                loss = (2*p-1)*scale-(a+r+1)*(gap+(a-1)*drift)
                if loss*(2*p+a+1-r) > correction:
                    lo = a+1
                else:
                    hi = a
            stops[r] = hi
            if hi == 1:
                break
    return stops


def admissible(xs, scale, p):
    if p < 1 or scale <= 0 or any(x < 0 or x > scale for x in xs):
        raise ValueError("expected p >= 1 and radii in [0, scale]")
    e, _ = symmetric(xs, p)
    if any(e[r+1] > scale**(r+1)*bound(p, p-r, p+1) for r in range(p)):
        return False
    stops = cutoffs(xs, scale, p)
    active = [r for r in range(1, p) if stops[r] > 1]
    if not active:
        return True
    # A cell (a,r) needs the preceding column only through a+1.
    ends = stops.copy()
    for r in reversed(active):
        ends[r-1] = max(ends[r-1], ends[r]+1)
    _, h = symmetric(xs, ends[0])
    column = h
    for r in active:
        column = [0]+[e[r]*h[a]-column[a+1] for a in range(1, ends[r]+1)]
        for a in range(2, stops[r]+1):
            if column[a] > scale**(a+r)*bound(p, p-r, p+a):
                return False
    return True


def check(xs, scale, p):
    gap = 2*p*scale-sum(xs)
    drift = scale-max(xs, default=0)
    stops = cutoffs(xs, scale, p)
    assert all(stops[r] >= stops[r+1] for r in range(1, p-1))
    nmax = p+max(max(stops)+3, 2*p+4)
    e, h = symmetric(xs, nmax)
    first = all(e[p-k+1] <= scale**(p-k+1)*bound(p, k, p+1)
                for k in range(1, p+1))
    suffix = [symmetric(xs[i:], nmax) for i in range(len(xs)+1)]
    valid = finite = True
    for k in range(1, p+1):
        r = p-k
        if r and gap > 0 and stops[r] > 1:
            a = stops[r]-1
            assert (sum(xs)+(a-1)*(scale-drift))*bound(p, k, p+a) > (
                a*scale*bound(p, k, p+a+1))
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
    assert (first and finite) == valid == admissible(xs, scale, p)


if __name__ == "__main__":
    count = 0
    for d in range(1, 10):
        for xs in combinations_with_replacement(range(4), d):
            for p in range(1, 7):
                check(xs, 3, p)
                count += 1
    # The largest dependency diagonal can occur after column one.
    assert cutoffs([84]*6, 100, 3) == [1, 2, 2]
    assert admissible([84]*6, 100, 3)
    for p in range(2, 11):
        for x in (75, 80, 84, 86, 88, 90, 92):
            for xs in ([x]*(2*p), [x-5, x+5]*p):
                check(xs, 100, p)
                count += 1
    print(count, "unequal radius checks passed")
