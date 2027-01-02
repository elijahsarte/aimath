"""OpenAI Codex. Transfer at infinitesimal exponent for the Euler kernel."""
from fractions import Fraction as Q
from lift_variations import Cap,kernels


def logs(n):
    H,_,A,_=kernels(n)
    L=[Cap(0),Cap(2,0,2),Cap(Q("3.8"),Q("5.4"),Q("8.6"))]
    for k in range(3,n+1):
        L.append(2*3**(k-1)*Cap(1,2*k,2*k*k))
    J=[sum(A[i]*(k+1-i)*L[k+1-i] for i in range(k+1)) for k in range(n)]
    return H,L,A,J



def check():
    from lift_euler import bounds
    n=180
    x=Q(1,18)
    H,L,A,J=logs(n)
    m=Q(".65")
    U=Cap(m,Q(".17"),Q("1.2"))
    t=U*x
    add=Cap(0)
    tail=Cap(0)
    power=Cap(1)
    for i in range(1,n):
        power=power*t
        add+=power*L[i+1]
        tail+=power*(J[i]+A[i+1]*Q((i+1)**2,768))*Q(1,2)
    R=Q(1,22)
    B,F,K=bounds(R)
    rho=m*x/R
    eps=(n+1)**2*rho**n
    assert (U.r+U.i)/m<Q(5,2) and U.i<=m
    assert Q(n+2,n+1)**4*rho<1
    large=eps*(K+(n+1)**2*B/(2*768*R))
    print(add.show(),tail.show(),float(large))
    assert add.m+eps*F<Q(".164") and add.i+eps*F<Q(".410") and add.r+eps*F<Q("1.34")
    assert tail.m+large<Q(".207") and tail.i+large<Q(".701") and tail.r+large<Q("2.79")
    y=Q("1.556")
    assert 1/y<m and Q(".410")/y**2 < U.i
    assert Q("3.34")/y/(2-x)+Q(".410")**2/y**3<U.r
    assert 32*(Q(1,3)+4*Q(".14"))<Q("5.4")**2
    assert (2+Q(".14")*Q("8.6"))**2+Q(".14")*Q("5.4")**2<Q("3.8")**2
    assert 2*3**2*(1+6+18)<8**3
    assert 3*Q(4,3)**2<8
    savings=(Q(".66")*(y+2-x)-Q(".410")**2)/(2+x)**2
    loss=(Q("1.79")*Q("2.414")+Q(".701")**2)/Q(".793")**2
    assert 23*savings>loss
    a=x/Q("1.9")
    # small-mu envelopes use a cruder quadratic absolute bound
    assert Q("1.72")+5*a+18*a**2/(1-3*a)<Q("1.9")
    assert a < m*x
    assert (Q("1.9")/(2-x))**23*(Q(".86") + Q(".207")+a*(5-Q("3.8"))*bounds(a)[0])<Q(".793")


    # Half radius covers the short exponents at p>=864
    x/=2
    savings=(Q("1.33")*(Q("1.638")+2-x)-Q(".205")**2)/(2+x)**2
    loss=(Q(".395")*Q("2.207")+Q(".3505")**2)/Q(".8965")**2
    assert 12*savings>loss
    a=x/Q("1.9")
    assert (Q("1.9")/(2-x))**12*(Q(".86")+Q(".1035")+a*Q("1.2")*bounds(a)[0])<Q(".8965")


def window():
    from lift_euler import bounds
    _,L,_,_=kernels(40)
    a=Q("1.825")/288
    assert 1/(1-8*a)-4*a-39*a*a<Q("1.027")
    t=Cap(Q(".7"),Q(".125"),Q(1))*Q(1,288)
    e=sum(t**(i-1)*L[i] for i in range(2,41))
    rem=(24*a)**40*bounds(Q(1,24))[1]
    assert e.m+rem<Q(".016") and e.i+rem<Q(".025") and e.r+rem<Q(".073")
    y=Q("1.58")
    assert 1/y<Q(".64") and Q(".025")/y**2<Q(".013")
    assert Q("2.073")/(2*y)+Q(".025")**2/y**3<Q(".66")
    B=Cap(Q(".64"),Q(".013"),Q(".66"))*Cap(Q("1.027"),Q(".027"),Q(".027"))*Q("2.004")
    assert B.m<Q("1.38") and B.i<Q(".13") and B.r<Q("1.5")
    for t,m,w,num,den in [(45,60,16,1,4),(51,40,13,1,4),(75,28,8,1,4),
                          (105,12,6,1,3),(213,6,3,3,8)]:
        ratio=(1+Q(w-1,m))**den/w**num
        assert (200*t**3)**den*ratio**t<1 and Q(t+1,t)**(3*den)*ratio<1
    assert (3200*429**3)**10<2**429 and Q(430,429)**30<2
    for s,c,b,m,lam,f in [(15,16,5,Q("6.25"),Q("2.5"),2),
                           (17,11,5,Q("6.25"),Q("2.5"),2),
                           (25,8,5,Q("6.25"),Q("2.5"),2),
                           (35,4,6,8,Q("3.3"),3),
                           (71,2,8,13,Q("4.4"),4),
                           (143,1,8,13,Q("5.3"),5)]:
        assert lam*(Q(1,f)-Q(1,s))>=1
        assert 1+lam+Q(".02")+Q("1.5")*5/9+Q(".39")<b
        assert 1+4*lam**2+Q(".04")+Q("3.1")**2+Q(".16")<m**2 and 3*lam<2*m
        q=Q("2.004")/((2-Q(1,c))*s)
        assert Q(".825")**3+2*q/(1-q)<1 and m*q<1
        odds=b*q+(m*q)**3/(1-(m*q)**2)
        evens=(m*q)**2/(1-(m*q)**2)
        loss=2*(odds+2*(q*evens+q*q*odds)/(1-q*q))
        print(s,float(loss))
        assert loss<Q(".96")


if __name__=='__main__':
    window()
    check()
