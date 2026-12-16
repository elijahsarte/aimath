"""Rational certificates for linear_rows.md by OpenAI Codex."""
from fractions import Fraction as F
from math import comb, prod, factorial
from singleton_paths import inverse
from reciprocal import goodman


def constants():
    a = F(3,2048)
    M = 1/(1-8*a)-4*a-39*a*a
    assert 3*(2+F(1,2048))*M < 7
    assert 2**22//2048-1 == 2047 and 2047 >= 16
    assert (32*2047**3)**22 < 2**2047
    assert F(2048,2047)**66 < 2
    assert 1+6*32+7+F(49,2)<256
    t = (2+F(1,2048))/2047
    T = t/(1-t)
    U = 256*t/(1-256*t)
    assert 2*T < F(1,4)
    assert 2*U*(1+2*T) < F(67,100)
    print('upper bound for loss multiplier',2*U*(1+2*T))


def law(j,t):
    """Compute law density by actual shuffle weights for small paths."""
    count = 0
    totals = [0]*t
    for pattern in range(1 << (t-1)):
        cuts = [0]+[a for a in range(1,t) if (pattern >> (a-1))&1]+[t]
        jumps = [b-a for a,b in zip(cuts,cuts[1:])]
        ones = [i for i,b in enumerate(jumps) if b==1]
        original = prod(2*(j+a) for a in cuts[:-1])
        simplex = prod(t-a for a in cuts[:-1])
        for mask in range(1<<len(ones)):
            marked = {i for k,i in enumerate(ones) if mask&(1<<k)}
            r = len(marked)
            if r==t:
                continue
            reduced = [b for i,b in enumerate(jumps) if i not in marked]
            lower = prod(2*(j+sum(reduced[:i])) for i in range(len(reduced)))
            ratio = F(lower*prod(2*(j+t-i) for i in range(1,r+1)),original)
            assert ratio>=1
            totals[r] += F(lower*factorial(r),simplex)
            count += 1
    assert totals == [inverse(j,t-r) for r in range(t)]
    return count


def compare(j,s,h):
    p=j+s-1
    V=[inverse(j,s+r) for r in range(h+1)]
    W=[comb(2*(j+s+r)+h-r-1,h-r) for r in range(h+1)]
    assert sum((-1)**r*x*y for r,(x,y) in enumerate(zip(V,W)))==goodman(p,s-1,h+1)
    for r in range(h):
        N=j+s+r
        assert F(V[r+1]*W[r+1],V[r]*W[r])==F((h-r)*(2*N+h-r),(s+r+1)*(N+j+1))
    for r in range(1,h+1):
        t=s+r
        if 16*r<=t:
            m=(t+7)//8
            factor=F(factorial(r)*V[r]*comb(m,r),
                     V[0]*prod(2*(j+s+l) for l in range(r)))
            assert factor>=F(1,32**r)
    return 1


if __name__=='__main__':
    constants()
    print(sum(law(j,t) for j in (1,3,99) for t in range(1,11)),
          'exact shuffle-law checks')
    print(sum(compare(j,s,h) for j in (1,9,100) for s in range(1,101)
              for h in range(1,9)), 'exact column and mass checks')
