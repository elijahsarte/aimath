"""OpenAI Codex. Price only local triangle counts with supported wedges."""
from triangle_incidence import curve, cache, Counter, exp_lower, check
from itertools import combinations


def support(K,row):
    types = [i for i, (m,*_) in enumerate(K) for _ in range(m)]
    # hosts[a,b,c] are vertices of type a with distinct stubs to b and c.
    hosts = Counter()
    for v, (a, neighbors) in enumerate(zip(types,row,strict=True)):
        for b,c in combinations(neighbors,2):
            hosts[a,b,c] |= 1 << v
            hosts[a,c,b] |= 1 << v
    for v, (a, neighbors) in enumerate(zip(types,row,strict=True)):
        possible = 0
        for b,c in combinations(neighbors,2):
            x = hosts[b,a,c] & ~(1<<v)
            y = hosts[c,a,b] & ~(1<<v)
            if x and y and (x|y).bit_count() >= 2:
                possible += 1
        d = len(neighbors)
        h = sum(K[j][1] for j in neighbors)
        yield d,h,min(possible,(h-d)//2)


@cache
def cap(d,h,tmax,k,mu,la):
    return max(x-t*la for t,x in enumerate(curve(d,h,k,mu)[:tmax+1]))


def constrained(K,row,F,k):
    records = Counter(support(K,row))
    budgets = []
    for m in ((0,220,260,288,310) if F else (0,)):
        mu = m*10**6
        lo, hi = 2800, 3800
        def test(t):
            la = t*10**6
            return sum(w*cap(d,h,r,k,mu,la) for (d,h,r),w in records.items())+15*la-4*F*mu
        while hi > lo:
            mid = (lo+hi)//2
            if test(mid) < test(mid+1):
                hi = mid
            else:
                lo = mid+1
        budgets.append(test(lo))
    return exp_lower(min(budgets))


if __name__ == '__main__':
    assert __debug__
    for i in (9,14):
        count = check(i,constrained)
        assert count['adaptive'] >= {9:4976,14:3866}[i]
