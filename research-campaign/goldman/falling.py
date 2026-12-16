"""OpenAI Codex. Retain falling numerator and exact small-h comparisons."""
from fractions import Fraction as Q
from lift_euler import bounds
from lift_variations import Cap,kernels
from log_paths import logs


def high():
    n=180
    H,L,A,J=logs(n)
    m=Q(".65")
    t=Cap(m,Q(".17"),Q("1.2"))*Q(1,18)
    tail=Cap(0)
    power=Cap(1)
    for i in range(1,n):
        power=power*t
        tail+=power*(J[i]+A[i+1]*Q((i+1)**2,324))*Q(1,2)
    R=Q(1,22)
    B,F,K=bounds(R)
    large=(n+1)**2*(m/(18*R))**n*(K+(n+1)**2*B/(2*324*R))
    print(tail.show())
    assert tail.m+large<Q(".212") and tail.i+large<Q(".74") and tail.r+large<Q("3.002")
    for k,c in [(18,18),(16,Q(55,3)),(14,19),(11,21),(8,24),(5,30)]:
        x=1/Q(c)
        a=x/Q("1.9")
        scale=18*x
        b=Q(".212")*scale
        assert (Q("1.9")/(2-x))**k*(Q(".86")+b+a*Q("1.2")*bounds(a)[0])<1-b
        saving=((2-Q("1.34")*scale)*(Q("1.72")-Q(".164")*scale+2-x)-(Q(".41")*scale)**2)/(2+x)**2
        loss=((Q("3.002")*scale-1)*(2+2*b)+(Q(".74")*scale)**2)/(1-b)**2
        assert k*saving>loss


def direct():
    _,L,_,_=kernels(40)
    a=Q("1.825")/110
    assert 1/(1-8*a)-4*a-39*a*a<Q("1.077")
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,110)
    e=sum(t**(i-1)*L[i] for i in range(2,41))
    rem=(24*a)**40*bounds(Q(1,24))[1]
    assert e.m+rem<Q(".043") and e.i+rem<Q(".076") and e.r+rem<Q(".24")
    y=Q("1.557")
    B=Cap(1/y,Q(".076")/y**2,Q("2.24")/(2*y)+Q(".076")**2/y**3)*Cap(Q("1.077"),Q(".077"),Q(".077"))*Q("2.01")
    assert B.m<Q("1.4") and B.i<Q(".17") and B.r<Q("1.68")
    assert (Q("1.76")*(2+y)-Q(".076")**2)/Q("2.01")**2>Q("1.54")
    assert 1-(1-Q("1.54")/5)**3>Q(3,5)
    assert Q(".17")**2*20<Q(".58") and Q(".17")**2*5<Q(".145")
    assert Q(".17")**2/2<Q("1.68")*Q(".1")
    for r in range(1,5):
        assert r*Q("1.4")**(r-1)<=2**r


def concentration(c,n0,f):
    from math import comb
    if c==1:
        assert (256*n0**3)**5<2**n0 and Q(n0+1,n0)**15<2
        return
    cut=(1-f)/2
    p=cut.denominator
    n=max(n0,150)
    w=max(2,int((4*c-3)*cut/(1-cut)))
    ratio=(1+Q(w-1,4*c-2))**p/w**cut.numerator
    assert (16*n**3)**p*ratio**n<1 and Q(n+1,n)**(3*p)*ratio<1,(c,n0,f,w)
    for n in range(n0,n):
        k=int(cut*n)+1
        if 16*n**3*comb(n,k)>=(4*c-2)**k:
            assert (16*n**3)**p*ratio**n<1,(c,n0,f,n)


def compare(c,a,h,f,forever=False):
    from math import prod
    s=int(a*h)+1
    concentration(c,s+1,f)
    b=1/f
    assert Q("1.54")*h*(Q("1.025")*b-1)>Q("1.025")*(b+Q(".25"))+Q("1.68") + Q(".58"),(c,h,f)
    coeff=Q("2.01")/(2-Q(1,c))
    q=coeff/a
    lam=1/(f-(1-f)/a)
    odd=even=o=e=Q(0)
    cutoff=100 if forever else h
    for r in range(1,cutoff+1):
        mult=q**r if forever else prod(coeff*(h-i)/(s+1+i) for i in range(r))
        den=prod(1/(f-(1-f)*Q(i,s)) for i in range(r)) if not forever else (f*(f-(1-f)/a))**(-int(r/2))*lam**(r%2)
        k=Q("1.1")*den
        d=Q("1.54")*h*(1-k)+k*r+Q(".275")+Q("1.7")*r*Q("1.5")**(r-1)+Q(".145")*4**r
        cost=Q("1.025")*b if r==1 else k+max(0,d)/3
        if r%2:
            odd+=cost*mult;o+=mult
        else:
            even+=cost*mult;e+=mult
    if forever:
        z=max(q*lam,4*q)
        assert 0<z<1
        tail=5*(cutoff+1)*z**(cutoff+1)/(1-z)**2
        odd+=tail;even+=tail;o+=tail;e+=tail
    loss=2*(odd+2*(o*even+e*odd))
    assert Q(".825")**h+2*(o+e)<1,(c,h,float(o+e))
    assert loss<1,(c,h,float(loss))
    return float(loss)


def check():
    for prev,c,fs in [(18,16,[47,53,55,59,61,62,64,65]),(16,12,[45,51,54,55,56,58,60,62]),
                      (12,8,[40,46,51,52,54,55,56,58]),(8,5,[35,40,44,46,47,48,49,50]),
                      (5,3,[24,28,31,32,34,35,36,37]),(3,2,[15]*8),(2,1,[10]*8)]:
        a=Q(110,prev)-1
        vals=[compare(c,a,h,Q(v,100),h==16) for h,v in enumerate(fs+[fs[-1]]*5+[{16:70,12:65}.get(c,fs[-1])],3)]
        print(c,max(vals))


if __name__=='__main__':
    direct()
    check()
    high()
