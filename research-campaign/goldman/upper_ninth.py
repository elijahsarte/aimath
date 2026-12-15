"""Rational certificates extending the signed-area argument through degree nine."""
from math import comb
from seventh import weight
from area import Q, upper, lower, constants

def exclude(R,S,C,row):
    r,u=R
    s,t=S
    c,d=C
    y=lower(max(0,1-u*t,r*s-1)**2+2*r*s*(1-d))
    if row==5 and t<=Q(37,10): return True
    if row==6 and t<=Q(19,5): return True
    if row==7 and t<=Q(9,2): return True
    if row==5 and (Q(3,98)*t**3+Q(7,2)*t+(1+2*t/7)*(7-s*s/7)/3<=20*y or 35<=20*y): return True
    if row==6 and 43*r+35*y>=35: return True
    if row==7 and 98*r+56*y>=21: return True
    k,L=constants(u)
    _,l=constants(r)
    v=(t*t+9*u*u-6*min(r*s*c,u*t*c))/4
    rad=upper((1+(u*u-min(r*s*c,u*t*c))/2+k*u*u*v)/(1-k)+L*L*v)
    h=Q(11,56)*s*s-Q(7,4)-max(r*s*d,u*t*d)/4
    m=2*max(0,c,-d)**2-1
    h+=3*min(r*r*m,u*u*m)/8
    h+=min(l*s*c,L*t*c)/2-3*max(l*r*(2*max(c*c,d*d)-1),L*u*(2*max(c*c,d*d)-1))/2
    if h>rad: return True
    K=u*u/(4*(1-u*u)*(5-u/(1-u)))
    for i in (4,3):
        K=u*u*(K+(1+2*K)**2/(4*(i-K)))
    mu=u*(1+2*K)/(2*(2-K))
    gamma=1/(2-K)
    A=4*(t/8+(2+4*t/7)/6)
    P=Q(11,8)*s-t**3*(Q(1,48)+Q(1,28)+Q(2,147))
    if h>0:
        C=upper(v)
        B=max(abs(r/2-mu),u/4)
        error=(B*L+mu*u)*C+u*u*t/16+u**3/8
        if P+A*h>error+rad*upper(gamma+(A+B)**2):return True
    return False

def run(row):
    stack=[((Q(0),Q(13,20)),(Q(37,10),Q(7)),(Q(-1),Q(1)),0)]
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


def fourier(s):
    z=s*s/49
    m3=8+12*z
    m4=16+48*z+6*z*z
    return m4*((s*s+15)*m3-7*m4)

if __name__=="__main__":
    assert [tuple(weight(n,k) for k in (1,2)) for n in (5,6,7)]==[(35,20),(64,35),(105,56)]
    for n in range(6,10):
        assert comb(8,n-1)<=weight(n,1)
        if n>=8:
            assert comb(7,n-2)+comb(7,n-1)<=min(weight(n,1)/7,weight(n,2))
    x=Q(7,4)
    assert x**4+48*x*x+192+64*x+48 < 24*35
    assert comb(8,4)<=35+20*x
    s=Q(37,10)
    for t in (Q(0),s):
        assert (Q(34,49)*t**4+(7-t*t/7)**2)**2*Q(49,17) < (8*35-14)**2
    assert 3*s**3/98+7*s/2+(1+2*s/7)*7/3 < 20
    assert fourier(Q(19,5))<64**2
    assert fourier(Q(9,2))<105**2
    cap=Q(13,20)
    t=Q(17,4)
    assert 3*t**3/98+7*t/2+(1+2*t/7)*7/3 < 20*(cap*s-1)
    assert 35<20*(cap*t-1)
    assert 70<cap*(43+35*s) and 77<cap*(98+56*s)
    rows=[run(n) for n in (5,6,7)]
    assert rows==[154,100,18]
