"""OpenAI Codex. Rational controls for trivalent real Möbius powers."""
from fractions import Fraction as Q
from math import comb, isqrt

from mobius_real_middle import envelope, weight, check_series


def up(x):
    return Q(isqrt((10**8*x.numerator)//x.denominator)+1,10**4)


def small():
    assert weight(3,1)==weight(3,2)==Q(7,3)
    # Direct recurrence through rows 4 and 5.
    a,b = Q(1),Q(3,7)
    for n in (3,4):
        a,b = ((12+2*n)*a+(n-1)*b)/(n+1),a
        assert a <= comb(n+3,5)
    # d=1,2
    c=max(Q(comb(6,d),comb(2,d-1)) for d in (1,2))
    assert Q(3,7)+2*envelope(3,2,c)<56


def discriminants():
    for t,cost in ((0,Q(8,23)),(Q(1,2),1),(1,1)):
        # Test 4M - ((12/pi)(1+v)+e)^2 at e=t*v.
        a=Q(600,157)
        A=Q(80,3)*t-(a+t)**2
        B=-4*cost-2*a*(a+t)
        C=60-a*a
        # Negative derivative throughout [0,1], positive at 1.
        assert B<0 and 2*A+B<0 and A+B+C>0


def box(u,U,v,V,r,R):
    if u>V or r>2*V or max(0,v-U)**2 + u*r*r/V>1:
        return True
    sq=min(Q(1),(1-v*v+V*U)**2-(1-V*V)*u*r*r/V)
    if sq < u*u:
        return True
    g=up(sq)
    low=u/g
    den=sum(Q(comb(2*k,k),4**k*(2*k+1))*low**(2*k) for k in range(5))
    length=Q(22,7)*g/den
    cur=total=Q(1)
    for j in (3,4,5):
        cur *= (3*length+(2*V-u)*j)/(j+1)
        total += cur
    return Q(3,7)+2*envelope(3,R,total)<56


def cover(bounds=(Q(0),Q(1),Q(0),Q(1),Q(0),Q(2)),depth=0):
    if box(*bounds):
        return 1,depth
    assert depth<30,bounds
    i=max((0,2,4), key=lambda i:(bounds[i+1]-bounds[i])*(1 if i==4 else 3))
    mid=(bounds[i]+bounds[i+1])/2
    a,b=cover(bounds[:i+1]+(mid,)+bounds[i+2:],depth+1)
    c,d=cover(bounds[:i]+(mid,)+bounds[i+1:],depth+1)
    return a+c,max(b,d)


def positive():
    a,b=Q(1),Q(3,7)
    for j in range(3,7):
        a,b=((12+j)*a+(j-1)*b)/(j+1),a
        assert a <= comb(j+3,5)
    factor=Q(1)
    for j in range(3,8):
        factor*=(6+up(Q(36+j*j)))/(j+1)
    correction=sum(3*(1-Q(10,t))/((t+2)*(t+8)) for t in range(11,501))+Q(3,500)
    assert correction<1
    assert Q(3,7)+2*envelope(3,1,Q(1))*Q(10,9)*factor/(1-correction)<252


if __name__=='__main__':
    small()
    discriminants()
    positive()
    print('signed boxes and maximum depth',cover(),flush=True)
    cases=0
    for d in (1,2,3,5,6,8,13,17):
        for h in (Q(0),Q(1,17),Q(3,5),Q(99,100)):
            for b,u,zeta in ((Q(1,3),Q(1,3),(Q(3,5),Q(4,5))),
                             (Q(1,2),Q(1,5),(-1,0)),(Q(99,100),Q(1,1000),(0,1))):
                cases+=check_series(3,d,h,b,u,zeta)
    print('coefficient checks',cases)
