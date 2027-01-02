"""OpenAI Codex. Rigid finite-p endpoint phase and transfer margins."""
from fractions import Fraction as F
from math import comb


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def phase(y):
    z=((y*y-1)/(y*y+1),2*y/(1+y*y))
    dx=(z[1]/y,-z[0]/y)
    assert mul((0,y),dx)==z
    H=z[1]*dx[0]
    assert H==z[1]-mul(z,z)[1]/2
    assert H>0


def margin(T):
    c=-(1-T)**2/2
    d=3*T*c
    raw=-(c+d)/2+T*c
    phase=(1+T)*(2-T)/2
    assert phase-raw==(1+T)*(3-T*T)/4>0
    if T<1:
        t=(1+T)/(1-T)
        assert 2/(t*(t+1))==(1-T)**2/(1+T)


def moment(p,k):
    x=F(k,p)
    a=F(p-k,p+k+1)
    b=F((p-k)*(p-k-1),(p+k+1)*(p+k+2))
    assert 0<=a*a<=2*b+a/p
    assert 0<=4*a-(1-x*x)+4*a/p<=12*(a*a+a/p)
    for n in (p+1,p+2,p+3,2*p,3*p+7,100*p):
        T=F(n-p,n+p)
        h=comb(n+p-1,2*p)
        r1=F(comb(n+p-2,2*p),h)
        r2=F(comb(n+p-3,2*p),h) if n>p+2 else F(0)
        assert abs(r1-T+(1-T)**2/(2*p))<=F(1,p*p)
        assert abs(r2-T*T+3*T*(1-T)**2/(2*p))<=F(4,p*p)
    return 6


if __name__=='__main__':
    assert __debug__
    for j in range(1,501):
        phase(F(j,37))
        margin(F(j-1,499))
    print('phase and gap',500,'rows',sum(moment(p,k) for p in range(2,81) for k in range(1,p+1)))
