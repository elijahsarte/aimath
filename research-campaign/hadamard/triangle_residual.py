"""OpenAI Codex. Cubic residuals of quartic contacts on integer walk counts."""
from triangle_back import records, events, check, Counter, cache, exp_lower, combinations
from triangle_radau import moments, contact, den, scale, unit, Z, hermite, bounds


@cache
def residual(degrees,t,i,j,k):
    d,h = len(degrees),sum(degrees)
    m = 6*k
    b = m+i+j
    c = m*(i+j)+i*j
    # With no four-cycle, the neighbor graph is a matching.
    if 2*t>d or h-d<2*t:
        return None
    # Coordinates after multiplying the cubic in A/6 by Z^3.
    center = 2*t*scale**3 - b*d*scale**2 - m*i*j
    adj = [(d+a-1)*scale**3+c*scale for a in degrees]
    loss = min(sum((v-b*scale**2*(a in s))**2 for a,v in enumerate(adj))
               for s in combinations(range(d),2*t))
    off = (h-d-2*t)*min(b%scale,(-b)%scale)**2*scale**4
    norm = center**2+loss+off
    # Jensen lower bound for the fifth divided difference, then M-X <= 2M.
    q = 3*Z + max(0,i+j+m)
    return unit*norm*(3*Z)**5//(Z**5*10*m*q**5)


@cache
def costs(degrees,t,k):
    d,h = len(degrees),sum(degrees)
    if not d:
        return [(0,0,0)]
    base = moments(d,h,t,0)
    entries = {(-324,228),(-396,180),(-480,168),(-480,120),(-552,120)}
    for f in range(5):
        z = contact(moments(d,h,t,f),k)
        if z:
            entries.add(z)
    out = []
    for i,j in entries:
        p = hermite(i,j,k)
        x = (unit*sum(a*b for a,b in zip(base,p))+den-1)//den
        g = (unit*p[4]*2*scale**4+den-1)//den
        out.append((x,g,residual(degrees,t,i,j,k)))
    assert sorted((x,g) for x,g,_ in out) == sorted(bounds(d,h,t,k))
    return out


@cache
def one(degrees,t,f,k,mu):
    terms = costs(degrees,t,k)
    # Split f=0 and f>=1, allowing separate contacts.
    d = len(degrees)
    zero = [x-r for x,g,r in terms if r is not None] if f == 0 else []
    pos = [x+(g+mu)*max(1,f) for x,g,r in terms if g <= -mu] if d>=2 else []
    return max(min(z) for z in (zero,pos) if z)


@cache
def cap(degrees,choices,k,mu,la):
    return max(one(degrees,t,f,k,mu)-t*la for t,f in choices)


def constrained(K,row,F,k):
    groups = Counter()
    for r,(d,h,j) in zip(row,records(K,row)):
        degrees = tuple(sorted(K[b][1] for b in r))
        assert (len(degrees),sum(degrees)) == (d,h)
        groups[degrees,j] += 1
    assert sum(groups.values()) == len(row)
    events['tested'] += 1
    budgets = []
    for m in ((0,220,260,288,310) if F else (0,)):
        mu = m*10**6
        lo, hi = 2800, 3800
        def test(t):
            la = t*10**6
            return sum(w*cap(a,r,k,mu,la) for (a,r),w in groups.items())+15*la-4*F*mu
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
        events.clear()
        count = check(i,constrained)
        assert sum(events.values()) == count['all']
        print(i,events,flush=True)
        assert count['adaptive'] >= {9:6749,14:3866}[i]
        print(residual.cache_info(),costs.cache_info(),flush=True)
