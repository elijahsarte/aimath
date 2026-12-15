"""Rational certificates extending the signed-area argument through degree eight."""
from math import comb
from seventh import weight
from area import Q, upper, lower, constants

def exclude(R,S,C,row):
    r,u=R
    s,t=S
    c,d=C
    if row==4 and t**3+6<=48: return True
    if row==3 and t*t<=4: return True
    if row==3 and t+4<=r*(2+4*s-t*t/3): return True
    if row==4 and 13+t*t/3<=r*(10*s-4): return True
    if row==5 and (t<=Q(19,5) or r*(s+1)>=2): return True
    if row==6 and (15*t+6<=64 or r*(58+35*s)>=50): return True
    y=lower(max(0,1-u*t,r*s-1)**2+2*r*s*(1-d))
    if row==5 and r+y>=1: return True
    if row==6 and 58*r+35*y>=15: return True
    if row==3 and t<4 and u*(t*t-4)<=2*(4-t)*y: return True
    if row==4 and t*t<21 and u*(t**3+6-48)<=3*(7-t*t/3)*y: return True
    k,L=constants(u)
    _,l=constants(r)
    v=(t*t+9*u*u-6*min(r*s*c,u*t*c))/4
    rad=upper((1+(u*u-min(r*s*c,u*t*c))/2+k*u*u*v)/(1-k)+L*L*v)
    h=Q(5,24)*s*s-Q(3,2)-max(r*s*d,u*t*d)/4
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
    stack=[((Q(0),Q(18,25)),(Q(2),Q(6)),(Q(-1),Q(1)),0)]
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
    cap=Q(18,25)
    assert [tuple(weight(n,k) for k in (1,2)) for n in range(3,7)]==[
        (5,4),(16,10),(35,20),(64,35)]
    for s in (Q(0),Q(7)):
        assert (s*s+7)/2<=5+4*s
    assert (2**3+21*2+14)<=6*16 and comb(7,3)<=16+10*2
    for n in range(5,9):
        assert comb(7,n-1)<=weight(n,1)
        if n>=7:
            assert comb(6,n-2)+comb(6,n-1)<=min(weight(n,1)/6,weight(n,2))
    for s in (Q(2),Q(6)):
        assert s+4<cap*(2+4*s-s*s/3)
    for s in (Q(3),Q(6)):
        assert 13+s*s/3<cap*(10*s-4)
    s=Q(19,5)
    assert (Q(5,18)*s**4+12*s*s+48)/8<35
    assert 2/(s+1)<cap and Q(50,58+35*3)<cap
    assert 15*3+6<64
    leaves=[run(row) for row in range(3,7)]
    assert leaves==[1593,405,91,26]
