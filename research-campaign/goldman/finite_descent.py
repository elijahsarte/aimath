"""Finite quantitative exclusion of every descending pair at p=2."""
from fractions import Fraction as Q
from math import factorial

def mul(a,b):
    u,v=a
    x,y=b
    return u*x-v*y,u*y+v*x

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def slit(A,B):
    # Parameters are cot(theta/2) and cot(eta/2).
    assert A>B>0
    z=Q(A*A-1,A*A+1),Q(2*A,A*A+1)
    w=Q(B*B-1,B*B+1),Q(-2*B,B*B+1)
    t=Q(1+B*B,1+A*A)
    return mul((t,0),mul(z,w)),mul((2*(1-t),0),z),t,Q(A,B)

def check():
    h1,b1,t1,L1=slit(9,2)
    h2,b2,t2,L2=slit(5,1)
    a=add(b1,mul(h1,add(b2,mul((2,0),h2))))
    delta=Q(65,10000)
    assert (a[0]-1)**2+a[1]**2>(1+delta)**2
    t=t1*t2
    L=L1*L2
    r=Q(1999,2000)
    R=Q(3999,4000)
    x=2*L*(1-r)/(1+r)
    assert x<1
    lower=delta*(1-r)*(1-x)**2/(x**4*t**2)
    N=160000
    assert (N+1)*(1-r/R)>40
    e=sum(Q(1,factorial(k)) for k in range(12))
    tail=4*R/(t*t*(1-R)**4*(1-r/R)*e**40)
    assert lower>8000000
    assert r/(1-r)**2+tail<5000000
    print('Exact angular-derivative and radial bounds exclude all pairs by row',N)

if __name__=='__main__':
    check()
