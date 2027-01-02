"""Even/odd Parseval with the analytic weight 1+a z²+b z⁴ on the scaled derivative."""
from hybrid import D, Q, R, THRESHOLD, j, powers, upper_sqrt, ceil
from angle_cover import RAISED
from functools import lru_cache


@lru_cache(maxsize=8192)
def moments(k):
    u,w=j.triple(*k)
    v=[[0,0] for _ in range(j.N+1)]
    for atom,m in zip(u,w,strict=True):
        for n,(x,y) in enumerate(powers(atom),2):
            v[n][0]+=x*m.numerator//m.denominator
            v[n][1]+=y*m.numerator//m.denominator
    return v


@lru_cache(maxsize=32)
def coefficients(rho):
    assert R<rho<1 and R==Q('.59')
    return [R*(R/rho)**n/(n+1) for n in range(j.N+1)]


def weighted(k,rho=Q('.81'),a=Q('.65'),b=Q(0), *, threshold=RAISED):
    assert THRESHOLD <= threshold < R
    assert __debug__ and 0<=a and a+abs(b)<1 and j.N==100 and D>=10**20
    if k[0]==0 or k[1]==1:
        return threshold
    v=moments(k)
    h=coefficients(rho)
    c=[[0,0] for _ in range(j.N+5)]
    # Every power has Euclidean error <= 2n/D; three weighted
    # complex floor products contribute <=6/D. Three further component
    # floors in the recurrence contribute <=3/D per component.
    error=ceil(Q(2*j.N+9)/(1-a-abs(b)))
    M=S=0
    for n in reversed(range(2,j.N+1)):
        for m in range(2):
            c[n][m]=v[n][m]*h[n].numerator//h[n].denominator-a.numerator*c[n+2][m]//a.denominator-b.numerator*c[n+4][m]//b.denominator
        x,y=c[n]
        if n==2:
            U=Q(x+error,D)
            M+=(abs(y)+error)**2
        elif n%2:
            S+=(abs(x)+error)**2+(abs(y)+error)**2
        else:
            M+=(abs(x)+error)**2+(abs(y)+error)**2
    M,S=Q(M,D*D),Q(S,D*D)
    tail=R*(R/rho)**(j.N+1)/((j.N+2)*(1-R/rho)*(1-rho*rho))
    d=threshold
    # Fixed tangent at the constrained first real coefficient.
    gap=R-d-tail-rho*rho*U-b*Q(c[4][0],D)-abs(b)*Q(error,D)
    if M==0 or gap<=0:
        return Q(-1)
    lam=gap/M
    if lam*(U-Q(2*error,D))+a-rho*rho<0:
        return Q(-1)
    energy=(a-rho*rho)**2+gap*gap/M
    slack=(1+a*a+b*b)/(1-rho*rho)**2-1-energy
    if slack<=0 or slack<lam*lam*S:
        return Q(-1)
    return d-upper_sqrt(slack*S)-tail


if __name__=='__main__':
    from tangent import bound
    k=Q(49,8000),Q(13,20)
    x,y=bound(k),weighted(k)
    print(float(x),float(y))
    assert x<Q('.448571') and y>Q('.44858304')
    z=weighted(k,Q('.808'),Q('.636'),Q('-.008'))
    print(float(z))
    assert z>Q('.44858305218')>y
