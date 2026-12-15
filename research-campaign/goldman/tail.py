"""Arithmetic certificate for the logarithmic Dirichlet upper sum."""
from fractions import Fraction as Q
from math import factorial


def ceildiv(a,b):
    return (a+b-1)//b


def integral(N=100, X=10):
    # Bound exp(-1/N) by successive Taylor sums.
    D=10**22
    a=sum(Q((-1)**i,N**i*factorial(i)) for i in range(11))
    b=a-Q(1,N**11*factorial(11))
    u=ceildiv(a.numerator*D,a.denominator)
    v=b.numerator*D//b.denominator
    lower=upper=D
    total=D
    for i in range(1,N*X):
        lower=lower*v//D
        upper=ceildiv(upper*u,D)
        total+=ceildiv(D*N*N*(D-lower),(D+lower)*i*i)
        total-=2*lower*lower*N//((D+lower)*i)
        total+=ceildiv(D*upper*upper,D*D-upper*upper)
    return Q(total,D*N)+Q(1,X)+Q(1,2*(2**(2*X)-1))


if __name__=='__main__':
    for n in range(8):
        def mul(k,*bases):
            if k>n:
                return 0
            return factorial(n)//factorial(n-k)*sum(a*b**(n-k) for a,b in bases)
        f=mul(0,(1,5),(-2,4),(2,2),(-1,1))-mul(1,(1,4),(-1,3),(-1,1),(1,0))
        f-=mul(2,(2,3),(-3,2),(1,0))
        f+=mul(3,(1,3))
        assert f>=0
    assert 5**8>4*4**8
    print(integral(),float(integral()))
    assert integral()<Q(143,100)
    E=Q(68,25)
    assert sum(Q(1,factorial(i)) for i in range(8))+Q(9,8*factorial(8))<E
    A=Q(313,500)
    assert A*sum(Q(47,100)**i/factorial(i) for i in range(5))>1
    C=20*Q(20,61)**5+Q(3,5)*Q(61,60)
    assert A**3*C*factorial(5)*E**5<5**5
    C=20*Q(20,51)**7+Q(4,7)*Q(51,50)
    assert 7*(C*E*A**4)**2<1
    assert 9*A*A<7
