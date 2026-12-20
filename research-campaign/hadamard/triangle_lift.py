"""OpenAI Codex. Four-cycle loads on incident edges for the cubic penalty."""
from itertools import product
from triangle_cubic import (scale, Z, unit, charge, den, check, events, costs, cache,
                            records, Counter, exp_lower, moments, contact, hermite)


@cache
def split(u, d):
    if d == 0:
        return [()] if u==0 else []
    return [(a,)+r for a in range(u+1) for r in split(u-a,d-1)]


@cache
def endpoint(n,f,d):
    # n two-step walks, f pair collisions
    if d == 1:
        return [(1,)*n] if f==0 else []
    return [(d,)*m+r for m in range(min(n//d,f//(d*(d-1)//2))+1)
            for r in endpoint(n-d*m,f-m*(d*(d-1)//2),d-1)]


@cache
def configurations(deg,t,f):
    d = len(deg)
    out = set()
    for a in split(2*t,d):
        if any(x>=min(d,u) for x,u in zip(a,deg)):
            continue
        q = sum(x*(x-1)//2 for x in a)
        if q>f:
            continue
        for ends in endpoint(sum(deg)-d-2*t,f-q,d):
            for w in split(2*f,d):
                # A simple four-cycle uses two distinct incident edges
                if any(x>f for x in w):
                    continue
                vec = tuple(sorted((d+u-1+y,x) for u,x,y in zip(deg,a,w)))
                out.add((vec,ends))
    return tuple(out)


@cache
def finite(deg,t,f,k):
    cfg = configurations(deg,t,f)
    if not cfg:
        return None
    base = moments(len(deg),sum(deg),t,f)
    entries = {(-324,228),(-396,180),(-480,168),(-480,120),(-552,120)}
    for u in range(5):
        z = contact(moments(len(deg),sum(deg),t,u),k)
        if z:
            entries.add(z)
    m = 6*k
    vals = []
    for i,j in entries:
        b,c = m+i+j,m*(i+j)+i*j
        center = 2*t*scale**3-b*len(deg)*scale**2-m*i*j
        off = [min((b*r)%scale,(-b*r)%scale)**2*scale**2 for r in range(5)]
        lower = min(sum((v*scale**2-b*scale*x+c)**2 for v,x in vec)
                    +sum(off[r] for r in ends) for vec,ends in cfg)
        norm = center**2+lower*scale**2
        q = 3*Z+max(0,b)
        penalty = max(unit*norm*(3*Z)**5//(Z**5*10*m*q**5),unit*norm*charge(i,j,k)//den)
        val = sum(a*x for a,x in zip(base,hermite(i,j,k)))
        vals.append((unit*val+den-1)//den-penalty)
    return min(vals)


@cache
def one(degrees,t,f,k,mu):
    terms = costs(degrees,t,k)
    d = len(degrees)
    if not d:
        return 0
    vals = [y+mu*u for u in range(f,3) if (y:=finite(degrees,t,u,k)) is not None]
    if d>=2:
        vals.append(min(x+(g+mu)*max(3,f) for x,g,_ in terms if g <= -mu))
    return max(vals)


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
        assert count['adaptive'] >= {9:7978,14:3871}[i]
        print(charge.cache_info(),finite.cache_info(),flush=True)
