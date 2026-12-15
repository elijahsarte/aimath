"""Rational interval verifier for two low bivalent rows."""
from fractions import Fraction as Q
from math import isqrt

scale=10**7

def upper(x):
    return Q(isqrt(max(x,0)*scale**2//1)+1,scale)

def lower(x):
    return Q(isqrt(max(x,0)*scale**2//1),scale)

def constants(r):
    k=r*r/(4*(1-r*r)*(5-r/(1-r)))
    for i in (4,3,2):
        assert 0 <= k < i
        k=r*r*(k+(1+2*k)**2/(4*(i-k)))
    assert 0 <= k < 1
    lam=r*(1+2*k)/(2*(1-k))
    return k,lam

def exclude(R,S,C,row):
    r,u=R
    s,t=S
    c,d=C
    if row==4 and t**3+5<=48: return True
    if row==3 and t*t<=5: return True
    if row==3 and t+4<=r*(Q(5,2)+4*s-Q(3,10)*t*t): return True
    if row==4 and Q(25,2)+Q(3,10)*t*t<=r*(6+10*s): return True
    y=lower(max(0,1-u*t,r*s-1)**2+2*r*s*(1-d))
    if row==3 and t<4 and u*(t*t-5)<=2*(4-t)*y: return True
    if row==4 and u*(t**3+5-48)<=3*(Q(15,2)-Q(3,10)*t*t)*y: return True
    k,L=constants(u)
    _,l=constants(r)
    v=(t*t+9*u*u-6*min(r*s*c,u*t*c))/4
    rad=upper((1+(u*u-min(r*s*c,u*t*c))/2+k*u*u*v)/(1-k)+L*L*v)
    h=Q(9,40)*s*s-Q(5,4)-max(r*s*d,u*t*d)/4
    m=2*max(0,c,-d)**2-1
    h+=3*min(r*r*m,u*u*m)/8
    h+=min(l*s*c,L*t*c)/2-3*max(l*r*(2*max(c*c,d*d)-1),L*u*(2*max(c*c,d*d)-1))/2
    if h>rad: return True
    if row==3:
        a=1+r*r/2-u*L
        b=1+u*u/2-r*l
        gap=max(abs(a-Q(3,4)*u*t),abs(b-Q(3,4)*r*s))
        D=t*upper(gap**2+Q(3,2)*b*u*t*(1-c))+3*u*u*L-Q(3,4)*r**3
        if D+2*u*rad<=5*r+4*y: return True
    return False

def run(row):
    stack=[((Q(0),Q(16,25)),(Q(2),Q(5)),(Q(-1),Q(1)),0)]
    count=0
    while stack:
        R,S,C,i=stack.pop()
        if exclude(R,S,C,row):
            count+=1
            continue
        if i>=36:
            raise AssertionError((row,R,S,C))
        parts=[R,S,C]
        j=i%3
        a,b=parts[j]
        for pair in ((a,(a+b)/2),((a+b)/2,b)):
            parts[j]=pair
            stack.append((*parts,i+1))
    print(row,count)
    return count

if __name__=='__main__':
    cap=Q(16,25)
    assert Q(11,5)**2<5
    for s in (Q(11,5),Q(5)):
        assert s+4 < cap*(Q(5,2)+4*s-Q(3,10)*s*s)
        assert Q(25,2)+Q(3,10)*s*s < cap*(6+10*s)
    third,fourth=run(3),run(4)
    assert (third,fourth)==(627,36)
