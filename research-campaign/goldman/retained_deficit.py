"""OpenAI Codex. Direct-power deficit in the first signed loss."""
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
        tail+=power*(J[i]+A[i+1]*Q((i+1)**2,540))*Q(1,2)
    R=Q(1,22)
    B,F,K=bounds(R)
    large=(n+1)**2*(m/(18*R))**n*(K+(n+1)**2*B/(2*540*R))
    print(tail.show())
    assert tail.m+large<Q(".21") and tail.i+large<Q(".72") and tail.r+large<Q("2.87")
    for k,c in [(23,18),(14,23),(8,36)]:
        x=Q(1,c)
        a=x/Q("1.9")
        scale=18*x
        b=Q(".21")*scale
        assert (Q("1.9")/(2-x))**k*(Q(".86")+b+a*Q("1.2")*bounds(a)[0])<1-b
        saving=((2-Q("1.34")*scale)*(Q("1.72")-Q(".164")*scale+2-x)-(Q(".41")*scale)**2)/(2+x)**2
        loss=((Q("2.87")*scale-1)*(2+2*b)+(Q(".72")*scale)**2)/(1-b)**2
        assert k*saving>loss


def direct():
    _,L,_,_=kernels(40)
    a=Q("1.825")/180
    assert 1/(1-8*a)-4*a-39*a*a<Q("1.05")
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,180)
    e=sum(t**(i-1)*L[i] for i in range(2,41))
    rem=(24*a)**40*bounds(Q(1,24))[1]
    assert e.m+rem<Q(".025") and e.i+rem<Q(".042") and e.r+rem<Q(".126")
    y=Q("1.575")
    assert 1/y<Q(".64") and Q(".042")/y**2<Q(".02")
    assert Q("2.126")/(2*y)+Q(".042")**2/y**3<Q(".68")
    B=Cap(Q(".64"),Q(".02"),Q(".68"))*Cap(Q("1.05"),Q(".05"),Q(".05"))*Q("2.006")
    assert B.m<Q("1.38") and B.i<Q(".13") and B.r<Q("1.5")
    assert (Q("1.874")*(2+y)-Q(".042")**2)/Q("2.006")**2>Q("1.4")
    assert 1-(1-Q("1.4")/5)**3>Q(3,5)
    assert Q(".13")**2*2*Q("7.02")/3<Q(".3")**2


def compare():
    for s,c,w,f in [(9,16,23,Q(4,9)),(10,11,18,Q(2,5)),(15,8,11,Q(4,9)),
                    (21,4,7,Q(1,3)),(44,2,3,Q(1,5)),(89,1,0,Q(1,7))]:
        t=3*s+1
        if w:
            cut=(1-f)/2
            p=cut.denominator
            ratio=(1+Q(w-1,4*c-2))**p/w**cut.numerator
            assert (200*t**3)**p*ratio**t<1 and Q(t+1,t)**(3*p)*ratio<1
        else:
            assert (3200*t**3)**70<2**(11*t) and Q(t+1,t)**210<2**11
        lam=1/(f-Q(1,s+1))
        q=Q("2.006")/((2-Q(1,c))*s)
        assert Q(".825")**3+2*q/(1-q)<1 and max(lam,4)*q<1
        def tail(r):
            z=lam*q
            def geom(x):
                return x**r/(1-x*x)
            return (Q("1.022")*geom(q)+Q(".55")*geom(z)*(r+2*z*z/(1-z*z))
                    +(geom(Q("3.1")*q)+Q(".085")*geom(4*q))/3)
        odds=(1/f+Q(".3"))*q+tail(3)
        evens=tail(2)
        loss=2*(odds+2*(q*evens+q*q*odds)/(1-q*q))
        print(s,float(loss))
        assert loss<Q(".91")


if __name__=='__main__':
    direct()
    compare()
    high()
