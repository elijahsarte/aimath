"""OpenAI Codex. Keep the powers' multiplicative slack in the Euler test."""
from fractions import Fraction as Q
from lift_euler import bounds
from lift_variations import Cap, kernels


def check():
    n=40
    H,L,A,J=kernels(n)
    c=32
    m=Q('.66')
    inv=Cap(m,Q('.18'),Q('1.21'))
    t=inv*Q(1,c)
    add=sum(t**(i-1)*L[i] for i in range(2,n+1))
    tail=sum(t**i*(J[i]+A[i+1]*Q((i+1)**2,c))*Q(1,2) for i in range(1,n))
    R=Q(1,24)
    B,F,K=bounds(R)
    rho=m/(c*R)
    eps=(n+1)**2*rho**n
    assert (inv.r+inv.i)/m<Q(5,2) and inv.i<=m
    assert Q(42,41)**4*rho<1
    large=eps*(K+41**2*B/(2*c*R))
    assert add.m+eps*F<Q('.162') and add.i+eps*F<Q('.396') and add.r+eps*F<Q('1.53')
    assert tail.m+large<Q('.212') and tail.i+large<Q('.685') and tail.r+large<Q('2.92')
    y=Q('1.72')-Q('.162')
    assert 1/y<inv.m and Q('.396')/y**2 < inv.i
    assert Q('3.53')/y/(2-Q(1,c))+Q('.396')**2/y**3<inv.r
    assert 1/Q('1.89')<m and Q('1.72')+Q('.162') < Q('1.89')
    assert (Q('1.89')/(2-Q(1,c)))**23*(Q('.86')+Q('.212'))<1-Q('.212')
    saving=(Q('.47')*(y+2-Q(1,c))-Q('.396')**2)/(2+Q(1,c))**2
    excess=Q('1.92')*Q('2.424')/Q('.788')**2+Q('.685')**2/Q('.788')**2
    print(float(saving),float(excess),float(large))
    assert 23*saving>excess

    # Direct powers and the four path ranges
    a=Q("1.825")/512
    M=1/(1-8*a)-4*a-39*a*a
    assert M<Q("1.015")
    assert bounds(a)[1] < Q(".28")
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,512)
    e=sum(t**(i-1)*L[i] for i in range(2,n+1))
    rem=(a/R)**40*F
    assert e.m+rem<Q(".01") and e.i+rem<Q(".014") and e.r+rem<Q(".04")
    y=Q("1.59")
    assert 1/y<Q(".64") and Q(".014")/y**2<Q(".01")
    assert Q("2.04")/(2*y)+Q(".014")**2/y**3<Q(".66")
    B=Cap(Q(".64"),Q(".01"),Q(".66"))*Cap(Q("1.015"),Q(".015"),Q(".015"))*Q("2.002")
    assert B.m<Q("1.38") and B.i<Q(".13") and B.r<Q("1.5")
    for t,mu,w in [(45,60,16),(93,28,8),(189,12,4)]:
        ratio=(1+Q(w-1,mu))**4/w
        assert (200*t**3)**4*ratio**t < 1
        assert Q(t+1,t)**12*ratio < 1
    for s,c,b,m in [(15,16,5,Q("6.25")),(31,8,5,Q("6.25")),
                    (63,4,5,Q("6.25")),(127,1,8,13)]:
        q=Q("2.002")/((2-Q(1,c))*s)
        assert Q(".94")**3+2*q/(1-q)<1
        odds=b*q+(m*q)**3/(1-(m*q)**2)
        evens=(m*q)**2/(1-(m*q)**2)
        loss=2*(odds+2*(q*evens+q*q*odds)/(1-q*q))
        assert loss<Q(".96")
        print(s,float(loss))


if __name__=='__main__':
    check()
