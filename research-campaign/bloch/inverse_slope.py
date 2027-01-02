"""OpenAI Codex. A one-sample bound for the first derivative of the radial projection."""
from fractions import Fraction as Q
from math import isqrt

R=Q('.59')
r=Q('.66')
rho=Q('.84')
l=Q('.44')
m=Q('.03')
N=80
P1=Q('.6')


def upper(x):
    assert x>=0
    D=10**14
    return Q(isqrt(x*D*D//1)+1,D)


def verify():
    assert __debug__ and 0<R<r<rho<1 and l>=0 and m>=0 and N>3
    def square(k):
        return (Q(k,k+1)*R**k-l*r**k)**2+(m*r**k)**2
    sample=upper(l*l+m*m)/(1-r*r)-m
    second=upper(square(2))
    ss=sum(square(k)/rho**(2*k) for k in range(3,N))
    x=(r/rho)**2
    tail=((1+l)**2+m*m)*x**N/(1-x)
    error=upper(((1-rho*rho)**-2-1)*(ss+tail))
    bound=R*(sample+second+error)
    assert bound<Q('.5992')<P1
    print('slope bound in trillionths',bound*10**12//1+1,flush=True)
    return bound


if __name__=='__main__':
    verify()
