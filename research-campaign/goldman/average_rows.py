"""OpenAI Codex. Rows from the averaged Euler estimates."""
from fractions import Fraction as Q
from lift_euler import bounds
from lift_variations import Cap,kernels
from average_euler import high


def direct():
    _,L,_,_=kernels(40)
    a=Q("1.825")/80
    assert 1/(1-8*a)-4*a-39*a*a<Q("1.112")
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,80)
    e=sum(t**(i-1)*L[i] for i in range(2,41))
    rem=(24*a)**40*bounds(Q(1,24))[1]
    assert e.m+rem<Q(".059") and e.i+rem<Q(".111") and e.r+rem<Q(".361")
    y=Q("1.541")
    B=Cap(1/y,Q(".111")/y**2,Q("2.361")/(2*y)+Q(".111")**2/y**3)*Cap(Q("1.112"),Q(".112"),Q(".112"))*Q("2.013")
    assert B.m<Q("1.46") and B.i<Q(".251") and B.r<Q("1.89")
    assert (Q("1.639")*(2+y)-Q(".111")**2)/Q("2.013")**2>Q("1.42")
    assert 1-(1-Q("1.42")/5)**3>Q(3,5)
    assert Q(".251")**2*Q(25,3)<Q(".53") and Q(".251")**2*5<Q(".316")
    assert Q(".251")**2/2<Q("1.89")*Q(".04")
    for r in range(1,5):
        assert r*Q("1.46")**(r-1)<=2**r


def concentration(c,n0,f):
    from math import comb
    if c==1:
        start=n0
        n0=max(n0,150)
        from math import prod
        A=prod(1-Q(8,9)*Q(2*i,10+i)**2 for i in range(10))
        ratio=3**int(100*f)*A**5
        assert (16*n0**3)**100*ratio**n0 < A**50 and Q(n0+1,n0)**300*ratio<1
        n0=start
    cut=(1-f)/2
    p=cut.denominator
    n=max(n0,150)
    w=max(2,int((4*c-3)*cut/(1-cut)))
    ratio=(1+Q(w-1,4*c-2))**p/w**cut.numerator
    assert c==1 or (16*n**3)**p*ratio**n<1 and Q(n+1,n)**(3*p)*ratio<1,(c,n0,f,w)
    for n in range(n0,n):
        k=int(cut*n)+1
        if c==1 or 16*n**3*comb(n,k)>=(4*c-2)**k:
            if c>1 and (16*n**3)**p*ratio**n<1:
                continue
            j=max((c-1)*n,241-n)
            A={(1,0):1}
            den=1
            for i in range(1,n+1):
                B={}
                den*=2*j+n+i
                for (last,m),v in A.items():
                    for bit,w in [(0,n-i),(1,2*j+2*i)]:
                        key=(bit,m+last*bit)
                        B[key]=B.get(key,0)+w*v
                A=B
            assert 16*n**3*sum(v for (_,m),v in A.items() if m<f*n)<den,(c,n0,f,n)


def compare(c,a,h,f,forever=False):
    from math import prod
    s=int(a*h)+1
    if c==12: s+=1
    concentration(c,s+1,f)
    b=1/f
    first=max(Q("1.06")*b,1+(Q("1.06")*(b+Q(".25"))+Q("1.89")+Q(".54"))/(Q("1.42")*h))
    assert Q("1.42")*h*(first-1)>Q("1.06")*(b+Q(".25"))+Q("1.89") + Q(".53"),(c,h,f)
    coeff=Q("2.013")/(2-Q(1,c))
    q=coeff/a
    lam=1/(f-(1-f)/a)
    odd=even=o=e=Q(0)
    cutoff=300 if forever else h
    for r in range(1,cutoff+1):
        mult=q**r if forever else prod(coeff*(h-i)/(s+1+i) for i in range(r))
        den=prod(1/(f-(1-f)*Q(i,s)) for i in range(r)) if not forever else (f*(f-(1-f)/a))**(-int(r/2))*lam**(r%2)
        k=Q("1.1")*den
        d=Q("1.42")*h*(1-k)+k*r+Q(".275")+Q("1.9")*r*Q("1.5")**(r-1)+Q(".316")*r*r*Q("1.46")**(2*r-2)
        cost=first if r==1 else k+max(0,d)/3
        if r%2:
            odd+=cost*mult;o+=mult
        else:
            even+=cost*mult;e+=mult
    if forever:
        z=max(q*lam,4*q)
        assert 0<z<1
        tail=5*(cutoff+1)*z**(cutoff+1)/(1-z)**2
        odd+=tail;even+=tail;o+=tail;e+=tail
    loss=2*odd*(1+e/(1-o))
    assert Q(".83")**h+2*o+e-(Q(".3")*coeff*h/(s+1) if h==3 else 0)<1,(c,h,float(o+e))
    assert loss<1,(c,h,float(loss))
    return float(loss)


def check():
    for prev,c,fs in [(16,12,[51,51,54,55,56,58,60,62]),
                      (12,8,[40,46,51,52,54,55,56,58]),(8,5,[35,40,44,46,47,48,49,50]),
                      (5,3,[24,28,31,32,34,35,36,37]),(3,2,[15]*8),(2,1,[12,12,14,15,16,16,16,16])]:
        a=Q(80,prev)-(c!=12)
        vals=[compare(c,a,h,Q(v,100),h==16) for h,v in enumerate(fs+[fs[-1]]*5+[{16:70,12:65}.get(c,fs[-1])],3)]
        print(c,max(vals))


if __name__=='__main__':
    direct()
    check()
    high()
