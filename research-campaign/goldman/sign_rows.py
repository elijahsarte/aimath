"""OpenAI Codex. Rows from the averaged Euler estimates."""
from fractions import Fraction as Q
from lift_euler import bounds
from sign_caps import high, caps, Cap


def direct():
    H,L,_,_=caps(40)
    H[2]=Cap(4,Q("3.1"),8)
    L[2]=Cap(5,Q("6.1"),Q("8.8"))
    assert 8*(Q(1,3)+Q(".8"))*4<Q("6.1")**2
    assert (2+Q(".2")*Q("8.8"))**2+Q(".2")*Q("6.1")**2<25
    assert (3+Q(".2")*Q(".8"))**2+Q(".2")*Q("3.1")**2<16
    a=Q("1.825")/60
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,60)
    e=sum(t**(i-1)*L[i] for i in range(2,41))
    rem=(24*a)**40*bounds(Q(1,24))[1]
    assert e.m+rem<Q(".061") and e.i+rem<Q(".092") and e.r+rem<Q(".228")
    y=Q("1.539")
    inv=Cap(1/y,Q(".092")/y**2,Q("2.228")/(2*y)+Q(".092")**2/y**3)
    assert inv.m+inv.i+inv.r<Q("1.825")
    ratio=sum((inv*Q(1,60))**i*H[i] for i in range(41))
    tail=(8*a)**41/(1-8*a)
    B=inv*(ratio+Cap(tail,tail,tail))*Q("2.017")
    assert B.m<Q("1.35") and B.i<Q(".084") and B.r<Q("1.57")
    assert (Q("1.772")*(2+y)-Q(".092")**2)/Q("2.017")**2>Q("1.53")
    assert 1-(1-Q("1.53")/5)**3>Q(3,5)
    assert Q(".084")**2*25<Q(".177") and Q(".084")**2*5<Q(".036")
    assert Q(".084")**2/2<Q("1.57")*Q(".15")
    for r in range(1,7):
        assert r*r*Q("1.35")**(2*r-2)<=2*3**r
        assert r*Q("1.35")**(r-1)<=2**r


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
            j=max((c-1)*n,181-n)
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


def compare(v,c,a,h,f,forever=False):
    from math import prod
    s=max(int(a*h)+1,int(Q(60*h,14))+2)
    gap=max(Q(1,14),Q(1,v)-Q(1,60))
    boost=1+gap/(2+Q(3,180)-gap)
    concentration(c,s+1,f)
    b=1/f/boost
    first=max(Q("1.02")*b,1+(Q("1.02")*(b+Q(".25"))+Q("1.57")+Q(".18"))/(Q("1.53")*h))
    assert Q("1.53")*h*(first-1)>Q("1.02")*(b+Q(".25"))+Q("1.57") + Q(".177"),(c,h,f)
    coeff=Q("2.017")/(2-(a+1)/60)
    q=coeff/a
    lam=1/(f-(1-f)/a)
    odd=even=o=e=Q(0)
    cutoff=300 if forever else h
    for r in range(1,cutoff+1):
        mult=q**r if forever else prod(Q("2.017")*(h-i)/(2-Q(s+i-1,60*h+1))/(s+1+i) for i in range(r))
        den=prod(1/(f-(1-f)*Q(i,s)) for i in range(r)) if not forever else (f*(f-(1-f)/a))**(-int(r/2))*lam**(r%2)
        k=Q("1.1")*den/boost**r
        d=Q("1.53")*h*(1-k)+k*r+Q(".275")+Q("1.6")*r*Q("1.5")**(r-1)+Q(".036")*r*r*Q("1.35")**(2*r-2)
        cost=first if r==1 else k+max(0,d)/3
        if r%2:
            odd+=cost*mult;o+=mult
        else:
            even+=cost*mult;e+=mult
    if forever:
        z=max(q*lam/boost,3*q)
        assert 0<z<1
        tail=5*(cutoff+1)*z**(cutoff+1)/(1-z)**2
        odd+=tail;even+=tail;o+=tail;e+=tail
    loss=2*odd*(1+e/(1-o))
    assert Q(".831")**h+2*o+e-(Q(".3")*Q("2.017")*h/(2-Q(s-1,60*h+1))/(s+1) if h==3 else 0)<1,(c,h,float(o+e))
    assert loss<1,(c,h,float(loss))
    return float(loss)


def check():
    for prev,c,fs in [(16,12,[46,52,54,56,58,60,61,62]),
                      (12,8,[Q(140,3),47,50,53,55,56,58,59]),(8,5,[44,44,45,45,46,46,47,47]),
                      (5,3,[32,32,32,33,34,35,36,37]),(3,2,[18]*8),(2,1,[12]*8)]:
        a=max(Q(60,14),Q(60,prev)-1)
        vals=[compare(prev,c,a,h,Q(v,100),h==16) for h,v in enumerate(fs+[fs[-1]]*5+[{8:66,12:65}.get(c,fs[-1])],3)]
        print(c,max(vals))


if __name__=='__main__':
    direct()
    check()
    high()
