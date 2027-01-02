"""OpenAI Codex. Chord estimate and factorial moments for insertion."""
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
        tail+=power*(J[i]+A[i+1]*Q((i+1)**2,432))*Q(1,2)
    R=Q(1,22)
    B,F,K=bounds(R)
    large=(n+1)**2*(m/(18*R))**n*(K+(n+1)**2*B/(2*432*R))
    print(tail.show())
    assert tail.m+large<Q(".212") and tail.i+large<Q(".73") and tail.r+large<Q("2.91")
    for k,c in [(22,18),(16,19),(6,27)]:
        x=Q(1,c)
        a=x/Q("1.9")
        scale=18*x
        b=Q(".212")*scale
        assert (Q("1.9")/(2-x))**k*(Q(".86")+b+a*Q("1.2")*bounds(a)[0])<1-b
        saving=((2-Q("1.34")*scale)*(Q("1.72")-Q(".164")*scale+2-x)-(Q(".41")*scale)**2)/(2+x)**2
        loss=((Q("2.91")*scale-1)*(2+2*b)+(Q(".73")*scale)**2)/(1-b)**2
        assert k*saving>loss


def direct():
    _,L,_,_=kernels(40)
    a=Q("1.825")/144
    assert 1/(1-8*a)-4*a-39*a*a<Q("1.057")
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,144)
    e=sum(t**(i-1)*L[i] for i in range(2,41))
    rem=(24*a)**40*bounds(Q(1,24))[1]
    assert e.m+rem<Q(".032") and e.i+rem<Q(".054") and e.r+rem<Q(".166")
    y=Q("1.568")
    assert 1/y<Q(".64") and Q(".054")/y**2<Q(".023")
    assert Q("2.166")/(2*y)+Q(".054")**2/y**3<Q(".70")
    B=Cap(Q(".64"),Q(".023"),Q(".70"))*Cap(Q("1.057"),Q(".057"),Q(".057"))*Q("2.007")
    assert B.m<Q("1.38") and B.i<Q(".13") and B.r<Q("1.57")
    assert (Q("1.834")*(2+y)-Q(".054")**2)/Q("2.007")**2>Q("1.6")
    assert 1-(1-Q("1.6")/5)**3>Q(3,5)
    assert Q(".13")**2*25<Q(".423")
    assert Q("4.8")*(2*Q("1.02")-1)>Q("1.02")*(2+Q(".25"))+Q("1.57") + Q(".423")
    for r in (2,3):
        assert (B**r).r<Q("1.6")*r*Q("1.5")**(r-1)


def compare():
    from math import comb
    for s,c,w,f,lam in [(7,16,20,Q(1,2),Q("2.17")),(8,13,16,Q(1,2),Q("2.14")),
                        (10,10,12,Q(1,2),Q("2.11")),(13,8,10,Q(1,2),Q("2.1")),
                        (17,4,7,Q(3,10),Q("3.6")),(35,2,4,Q(1,6),Q("6.5")),
                        (71,1,0,Q(1,8),Q("8.5"))]:
        t=3*s+1
        if w:
            cut=(1-f)/2
            p=cut.denominator
            if c>=8:
                for n in range(t,150):
                    k=int(cut*n)+1
                    assert 16*n**3*comb(n,k)<(4*c-2)**k
                t=150
            ratio=(1+Q(w-1,4*c-2))**p/w**cut.numerator
            assert (16*t**3)**p*ratio**t<1 and Q(t+1,t)**(3*p)*ratio<1
        else:
            assert (256*t**3)**40<2**(7*t) and Q(t+1,t)**120<2**7
        assert lam**2*f*(f-(1-f)/s)>=1
        q=Q("2.007")/((2-Q(1,c))*s)
        assert Q(".825")**3+2*q/(1-q)<1 and max(lam,4)*q<1
        def early(r):
            k=Q("1.1")*lam**r
            d=k*(r-4)+4+Q(".275")+Q("1.6")*r*Q("1.5")**(r-1)+Q(".085")*4**r
            return q**r*(k+max(0,d)/3)
        def tail(r):
            z=lam*q
            def geom(x):
                return x**r/(1-x*x)
            return (Q("1.275")*geom(q)+Q(".55")*geom(z)*(r+2*z*z/(1-z*z))
                    +(geom(Q("3.1")*q)+Q(".085")*geom(4*q))/3)
        odds=Q("1.02")/f*q+early(3)+tail(5)
        evens=early(2)+tail(4)
        loss=2*(odds+2*(q*evens+q*q*odds)/(1-q*q))
        print(s,float(loss))
        assert loss<Q(".95")


if __name__=='__main__':
    direct()
    compare()
    high()
