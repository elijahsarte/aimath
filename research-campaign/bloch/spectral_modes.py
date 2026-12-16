"""OpenAI Codex. Adaptive chart tails and extra orthogonal edge modes."""
from local_spectrum import Q, credit, labels, select, trace_cap, edges, key, AG
from radial_credit import (polynomial, rho, ii, modes, terms, coefficients,
                           tensor, square, box, one, zero, N)
from strip_certs import alpha
from edge_credit import moment, exact
from functools import lru_cache


basis = [(m,e,j) for m in range(13) for e in range(1+(m>0))
         for j in range(9-m//2)]
assert set(modes).issubset(basis)


@lru_cache(None)
def tail(word):
    from math import isqrt
    z = key(word)[1][0]
    z2 = (z*z.cc()).lo()
    a = Q(isqrt(int(z2*10**12)),10**6)
    assert a*a <= z2 and Q('.69') < a <= 1 and rho*rho+Q(1,4) < Q('.662')**2
    options = []
    for j in range(79,100):
        r = Q(j,100)
        cap = r*(alpha.hi()+r**3)/(1+alpha.hi()*r**3)
        if a > cap:
            mx = (1+cap)/((1-r*r)*(a-cap))
            options.append(mx*(Q('.662')/r)**N/(1-Q('.662')/r))
    return min(options)


def half(weights,p,w,l):
    if not any(weights[abs(i)] for i in p):
        return [zero]*len(basis), Q(0)
    o,g = coefficients(w,l)
    x,y,b = tensor(weights,p)
    t,d = (x+y)/2-one,(y-x)/2-ii*b*((-1)**o)
    values = []
    for m,e,j in basis:
        u,v = (sum(a*b for a,b in zip(g,terms(m,e,j,h))) for h in (0,1))
        values.append(t*u+d*v)
    return values,(trace_cap(weights,p)-1)*tail(w)


def norm(m,e,j):
    return rho**(2*m+4)*(1 if m else 2)/(m+2+2*j)


@lru_cache(None)
def projection(e):
    # Left-half moment of the kink times the negative Laplacian of each
    # smooth mode. moment() is twice the half-disk integral.
    p = e+1
    size = norm(p,e,0)
    entries = {}
    for m,u,j in basis:
        if u != e or (m+u)%2:
            continue
        def piece(r):
            return moment(p+r,m+r)+moment(p+m+r,r)*((-1)**e)
        value = sum((exact(rho*rho)*piece(r)-piece(r+1))
                    *exact(2*(m+1+r)*a/rho**(2*r))
                    for r,a in enumerate(polynomial(m,j)[0]))
        size -= square(value)/norm(m,u,j)
        entries[m,u,j] = value*exact(1/norm(m,u,j))
    assert size>0
    return size,entries


def price(weights,p,q,w,u,l):
    left,err1 = half(weights,p,w,l)
    right,err2 = half(weights,q,u,l)
    allowance = max(err1,err2)
    total = Q(0)
    pairings = {}
    jump = {}
    for (m,e,j),b,c in zip(basis,left,right):
        err = allowance*(m+2)*rho**(m+3)*polynomial(m,j)[2]/2
        pair = b+c*((-1)**(m+e))
        value = box(pair.lo()-err,pair.hi()+err)
        pairings[m,e,j] = value
        if m == e+1 and j == 0:
            s = b+c
            jump[e] = box(s.lo()-err,s.hi()+err)
        total += square(value)/norm(m,e,j)
    for e in (0,1):
        size,entries = projection(e)
        reduced = jump[e]-sum(pairings[k]*a for k,a in entries.items())
        total += square(reduced)/size
    return total


def tests(weights, price=price):
    weights = tuple(weights)
    records = {}
    lab = labels(records)
    patterns = {k:tuple(next(iter(t),0) for t in pat) for k,pat in lab.items()}
    assert all(len(t)<=1 for a in lab.values() for t in a)
    caps = {k:trace_cap(weights, pat) for k,pat in patterns.items()}
    center = {k:credit(weights,v,16)/caps[k] for k,v in records.items()}
    pairs = {}
    for p,q,w,u,l in edges():
        raw = price(weights,p,q,w,u,l)
        for j in range(3):
            for sign in (-1,1):
                def image(v):
                    return key(tuple((j+sign*t)%3 for t in v))[0]
                i,h = image(w),image(u)
                pair = tuple(sorted((i,h)))
                c = max(caps.get(i,1),caps.get(h,1),
                        trace_cap(weights,p),trace_cap(weights,q))
                pairs[pair] = max(pairs.get(pair,0),raw/c)
    return select(center,pairs)


if __name__ == '__main__':
    assert __debug__
    from projected_price import W
    gain = Q('.00000991384115')
    print(len(basis),[float(projection(e)[0]/norm(e+1,e,0)) for e in (0,1)],flush=True)
    extra = tests(W)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra>Q('.000001073188129')
    assert gain+extra>Q('.000010987029279')
    assert AG/(1+gain+extra)<Q('.471856469152')
