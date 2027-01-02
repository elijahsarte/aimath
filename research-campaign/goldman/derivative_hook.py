"""OpenAI Codex. Exact derivative-hook transfers and limiting tests."""
from fractions import Fraction as Q
from math import comb
from derivative_prefix import goodman


def cost(d, s, r):
    return sum(r**(i+1)*comb(d,s-i) for i in range(s+1))/comb(d,s)


def hook(d, s, t):
    return comb(t+s-1,s)*comb(d+t-1,t+s)


def budget(d, s, t):
    return Q((d+t-1)*(d-s),d*(d+t-1-s))


def replay(p, poles, b):
    d = 2*p+1
    v = [Q(1)]
    for a in poles:
        v = [x-a*y for x,y in zip(v+[0],[0]+v)]
    assert len(v) == d+1
    h = [Q(1)]
    for i in range(1,p+13):
        h.append(-sum(v[j]*h[i-j] for j in range(1,min(i,d)+1)))
    e = [Q(1)]
    for i in range(1,p+1):
        e.append((-1)**i*v[i]+b*e[-1])
    rows = 0
    for k in range(1,p+1):
        s = p-k
        # V F' = (1+bz) P, with initial F' = z^(k-1) mod z^p.
        poly = [Q(0)]*(k-1)+[(-1)**i*e[i] for i in range(s+1)]
        rhs = [x+b*y for x,y in zip(poly+[0],[0]+poly)]
        deriv = []
        for i in range(p+12):
            deriv.append((rhs[i] if i<=p else Q(0))-
                         sum(v[j]*deriv[i-j] for j in range(1,min(i,d)+1)))
        assert deriv[:p] == [int(i==k-1) for i in range(p)]
        for t in range(1,13):
            n = p+t
            base = sum(v[i]*h[t+s-i] for i in range(s+1))
            assert abs(base)<=hook(d,s,t)
            assert deriv[n-1] == base+(-1)**s*b*h[t-1]*e[s]
            if set(poles)=={Q(1)} and b>=0:
                assert (abs(deriv[n-1])*k<=goodman(p,k,n)*n) == (
                    cost(d,s,b)<=budget(d,s,t))
            if cost(d,p-1,abs(b))<=Q(d-p+1,d):
                assert abs(deriv[n-1])*k<=goodman(p,k,n)*n
            rows += 1
    return rows


def controls():
    rows = 0
    for p in range(1,25):
        d = 2*p+1
        for r in [Q(1,3),Q(1,2),Q(1)]:
            previous = 0
            for s in range(p):
                current = cost(d,s,r)
                assert current >= previous
                previous = current
                if r==Q(1,3):
                    assert current < Q(d-s,d)
                for t in (1,2,5,17,98):
                    n,k = p+t,p-s
                    slack = goodman(p,k,n)*n/k-hook(d,s,t)
                    assert slack == budget(d,s,t)*comb(d+t-2,t-1)*comb(d,s)
                    assert Q(d-s,d)<=budget(d,s,t)<=1
                    rows += 1
    return rows


if __name__=='__main__':
    assert __debug__
    rows = 0
    for p in range(1,10):
        d = 2*p+1
        for poles in [[Q(1)]*d,[Q((-1)**i,i%3+1) for i in range(d)]]:
            for b in [Q(-1,2),Q(0),Q(1,3),Q(1,2),Q(1)]:
                rows += replay(p,poles,b)
    # p=2, r=3/4 yields 69/80, between 4/5 and 1.
    r = Q(3,4)
    assert budget(5,1,10)<cost(5,1,r)<budget(5,1,1)
    print("scalar checks, direct derivative transfers",controls(),rows)
