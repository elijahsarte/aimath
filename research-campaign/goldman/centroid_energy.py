"""OpenAI Codex. Exact checks of the transported boundary energy."""
from fractions import Fraction as Q


def transfer(p,k,n):
    e=Q(p-k,p+k)
    T=Q(n-p,n+p)
    q=T/(1+T)
    E=1/(1+e*(1-T)**2/(T*(1+e)**2))
    assert q/E==Q(n*n-k*k,2*n*(n+p))
    assert (-1+4*e/(1+e)**2)<0


def correction(T,P,D,DD):
    q=T/(1+T)
    dq=1/(1+T)**2
    ddq=-2/(1+T)**3
    first=dq*P*P/2+q*P*D
    second=ddq*P*P/2+2*dq*P*D+q*(D*D+P*DD)
    assert 2*first+T*second-q*P*(2*D+T*DD)==(1+T)*(dq*P+q*D)**2


def energy(b):
    n=len(b)-1
    u=sum(j*b[j]**2 for j in range(1,n))
    v=sum((2*j+1)*b[j]*b[j+1] for j in range(1,n))
    a=sum((2*j+1)*(b[j]-b[j+1])**2 for j in range(1,n))
    assert 4*u-2*v==b[1]**2+a
    assert a>0


def weight(T,x):
    # x = real part of w. Compute the real part of its image z.
    c=(2*T+(1+T*T)*x)/(1+2*T*x+T*T)
    assert (1+T)*(1-c)/(1-2*T*c+T*T)==(1-x)/(1+T)
    # Check the unshifted Poisson weight independently.
    t=(1+T)/(1-T)
    y2=(1+c)/(1-c)
    assert t*(1+t)/(t*t+y2)==(1+T)*(1-c)/(1-2*T*c+T*T)


if __name__=='__main__':
    assert __debug__
    rows=systems=0
    for p in range(2,101):
        for k in range(1,p+1):
            for n in (p+1,2*p,p*p+3):
                transfer(p,k,n)
                rows+=1
            weight(Q(k-1,p),Q(2*k-p-1,p))
            correction(Q(k,p),Q(2*k-p,3),Q(k*k-p,5),Q(p-3*k,7))
            energy([0]+[Q((-1)**j*(j*j+p),k+2*j) for j in range(1,k+1)]+[0])
            systems+=1
    print(rows,'transfers and',systems,'energy, weight and derivative checks passed')
