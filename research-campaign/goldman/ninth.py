"""Rational certificates extending the signed-area argument through degree nine."""
from math import comb
from seventh import weight
from area import Q, upper, lower, constants

def exclude(R,S,C,row):
    r,u=R
    s,t=S
    c,d=C
    if row==4 and t**3+7<=48: return True
    if row==3 and t*t<=3: return True
    if row==3 and t+4<=r*(Q(3,2)+4*s-Q(5,14)*t*t): return True
    if row==4 and Q(27,2)+Q(5,14)*t*t<=r*(10*s-19): return True
    y=lower(max(0,1-u*t,r*s-1)**2+2*r*s*(1-d))
    if row==4 and Q(16,49)*t*t+u*(1+2*t/7)*(7-s*s/7)/3<=(Q(13,2)-3*t*t/98)*y+16*r: return True
    if row==3 and t<4 and u*(t*t-3)<=2*(4-t)*y: return True
    if row==4 and 5*t*t<91 and u*(t**3+7-48)<=3*(Q(13,2)-Q(5,14)*t*t)*y: return True
    k,L=constants(u)
    _,l=constants(r)
    v=(t*t+9*u*u-6*min(r*s*c,u*t*c))/4
    rad=upper((1+(u*u-min(r*s*c,u*t*c))/2+k*u*u*v)/(1-k)+L*L*v)
    h=Q(11,56)*s*s-Q(7,4)-max(r*s*d,u*t*d)/4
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
    if row==4:
        K=u*u/(4*(1-u*u)*(5-u/(1-u)))
        for i in (4,3):
            K=u*u*(K+(1+2*K)**2/(4*(i-K)))
        mu=u*(1+2*K)/(2*(2-K))
        gamma=1/(2-K)
        a0=-u*t**3/2
        a1=-r*s**3/2
        b0=(3*(1+r*r)/4-3*u*L/2)*s*s
        b1=(3*(1+u*u)/4-3*r*l/2)*t*t
        g0=-u/2-u**3+(1+5*r*r)*l-u*mu*(L+u)
        g1=-r/2-r**3+(1+5*u*u)*L
        d0=3*r*r/4-u**4/4-(2+u*u)*3*u*L/2
        d1=3*u*u/4-r**4/4-(2+r*r)*3*r*l/2+3*u*u*mu*(L+u)
        if b0<0: return False
        z=max(abs(2+r*r-2*u*mu-3*u*t),abs(2+u*u-3*r*s))
        M=upper(z*z+6*(2+u*u)*u*t*(1-c)+4*u*u*gamma)
        cmin=max(0,c,-d)
        e0=min(g0*t,g0*s)
        e1=max(g1*t,g1*s)
        m=max(abs(b+a*cc+dd*(2*cc2*cc2-1)) for a in (a0+e0,a1+e1)
              for b in (b0,b1) for dd in (d0,d1) for cc in (c,d) for cc2 in (c,d,cmin))
        h=max(abs(a-2*dd*cc) for a in (a0-e1,a1-e0) for dd in (d0,d1) for cc in (c,d))
        if upper(m*m+h*h*(1-cmin*cmin))+rad*M<=16*r+10*y: return True
    return False

def run(row):
    stack=[((Q(0),Q(3,5) if row==3 else Q(1,2)),(Q(17,10),Q(7)),(Q(-1),Q(1)),0)]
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


if __name__=="__main__":
    for s in (Q(17,10),Q(7)):
        assert 5*s*s/14-4*s+Q(7,2)+(4+s/7)*Q(5,3)<5
    for s in (Q(3),Q(7)):
        assert 32*s*s/49-5*(s-2)+7<16
    for s in (Q(0),Q(8)):
        assert (s*s+8)/2<=5+4*s
    for s in (Q(0),Q(4)):
        assert (s**3+24*s+16)/6<=16+10*s
    assert comb(8,3)<=16+10*4
    assert [run(n) for n in (3,4)]==[4519,795]
