"""Exact phase budgets for the Koebe chain and explicit two-map example."""
from fractions import Fraction as Q

def phase(p):
    N=6*p
    mu=second=weight=total=Q(0)
    for i in range(1,N+1):
        d=2**(i-1)*(1-Q(i+1,N))
        h=d-total
        assert h==1-Q(2**i,N)
        total+=d
        w=Q(3,4**i)
        mu+=w*h
        second+=w*h*h
        weight+=w
    assert -total==1
    tail=Q(1,4**N)
    assert weight+tail==1
    mu+=tail
    second+=tail
    assert mu==1-Q(3,N)*(1-Q(1,2**N))
    assert second-2*mu+1==Q(3,N)
    variance=second-mu**2
    assert mu>Q(3,4)
    assert mu**2-(p-1)*variance>Q(1,16)

def two_maps():
    c=Q(1,10)
    cos=(c*c-1)/(c*c+1)
    sin=2*c/(c*c+1)
    assert cos*cos+sin*sin==1
    t=1/(2-2*cos)
    assert t==Q(101,400)
    assert 2*(1-t)+2*t*cos==1 and 2*t*sin==c
    assert 1+(1+c*c)/4-c==Q(461,400)>1

if __name__=='__main__':
    two_maps()
    for p in range(2,51):
        phase(p)
    for p in (100,200,500):
        phase(p)
    assert Q(3,4)**2-Q(1,2)==Q(1,16)
    print('Exact two-map example and 52 chain variance checks passed')
