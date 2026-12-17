"""OpenAI Codex. Exact controls for bivalent real Möbius powers."""
from fractions import Fraction as Q
from math import comb, isqrt

from mobius_real_exponents import series, norm_square, add, scale


def bernstein_half(coeff):
    n = len(coeff)-1
    for j in range(n+1):
        assert sum(c*Q(comb(j,i),2**i*comb(n,i))
                   for i,c in enumerate(coeff[:j+1])) >= 0


def sine():
    # t=4/m, q=sin(pi*t/2). 7*t + 5.6*t*cos(pi*t/2) - (8-t)*q >= 0.
    a,b = Q(157,100), Q(11,7)
    k = Q(28,5)
    # t in [0,1/2], divide by t.
    bernstein_half([7+k-8*b,b, -k*b*b/2+8*a**3/6,-a**3/6,
                    k*a**4/24-8*b**5/120,b**5/120,-k*b**6/720])
    # y=1-t in [0,1/2].
    bernstein_half([0,k*a-8,7*a*a/2-k*a,a*a/2-k*b**3/6,
                    k*b**3/6-7*b**4/24,-b**4/24])
    assert k*k < 32
    # Bound exp(2/11) by a geometric tail from degree 2.
    x=Q(2,11)
    assert 1+x+x*x/2/(1-x/3) < Q(121,100)


UNIT = 10**9


def ceil(q):
    return -(-q.numerator//q.denominator)


def upper_eta(t,T,b,B,s,S):
    # t <= 1/(m-1) <= T. L <= cot(2*pi/m)/(m-1).
    x=Q(44,7)*T/(1+T)
    y=Q(157,25)*t/(1+t)
    L=max(0,(1-3*T)*Q(7,44),t*(Q(157,100)-x),
          (1+t)*Q(7,44)*(1-x*x/2+x**4/24-x**6/720)/(1-y*y/6+y**4/120))
    D=1-b*b
    right=D+2*(T if S>=b else t)*(S*S-b*b)
    if right<0:
        return -1
    left=t*(t+Q(1,2))+L*L/D
    assert left>0
    q=right/left
    return min(ceil(2*(S+B)*UNIT),isqrt((q.numerator*UNIT**2)//q.denominator)+1)


def up(x,y):
    return (x+y-1)//y


def check(t,T,h,H,b,B,s,S):
    e=upper_eta(t,T,b,B,s,S)
    if e<0 or e < 2*UNIT*max(0,s-B,b-S):
        return True
    values=[0]*21
    z=UNIT
    for k in range(21):
        v=z
        for j in range(k,21):
            values[j]+=v
            q=(j+2+H)*B/(j-k+1)
            v=up(v*q.numerator,q.denominator)
        q=max(Q(0),1-(k+h)*t)/(k+1)
        z=up(z*e*q.numerator,UNIT*q.denominator)
        if not z:
            break
    for j in range(3,21):
        n=j+1
        bound=n*n*(2*(n*n-4)+s*(n*n-1))*UNIT
        if 12*max(values[:j+1])*(Q(121,100) if n==21 else 1)>bound:
            return False
    return True


def cover(d,bounds,depth=0):
    l,r,b,B,s,S=bounds
    if d:
        h,H=l,r
        t,T=1/(d-1+H),1/(d-1+h)
    else:
        h,H=Q(0),Q(1)
        t,T=l,r
    if check(t,T,h,H,b,B,s,S):
        return 1,depth
    assert depth<30,bounds
    i=max((0,2,4),key=lambda j:(bounds[j+1]-bounds[j])*[1 if d else 50,0,4,0,1][j])
    mid=(bounds[i]+bounds[i+1])/2
    a,b=cover(d,bounds[:i+1]+[mid]+bounds[i+2:],depth+1)
    c,e=cover(d,bounds[:i]+[mid]+bounds[i+1:],depth+1)
    return a+c,max(b,e)


def controls():
    count=0
    for d in (4,5,9,11):
        for h in (Q(0),Q(1,17),Q(3,5),Q(99,100)):
            for b,u,zeta in ((Q(1,3),Q(1,3),(Q(3,5),Q(4,5))),
                             (Q(1,2),Q(1,5),(-1,0)),(Q(99,100),Q(1,1000),(0,1))):
                m=d+h
                a=add(scale(zeta,u),(-b,0))
                assert norm_square(a)<=1 and m<=12
                assert 4*u*u<=norm_square(add((1-b*b,0),scale(zeta,b*u)))
                C=series(m,a,(b,0),25)
                z=series(d-1,(u-b,0),(b,0),24)
                q=series(2+h,(0,0),(b,0),24)
                G=[sum(z[i][0]*q[j-i][0] for i in range(j+1)) for j in range(25)]
                for j in range(1,24):
                    assert (j+1)*G[j+1]==(((d-1)*u+(2+h)*b+(2*b-u)*j)*G[j]
                                          +b*(u-b)*(j+1+h)*G[j-1])
                    assert j*(j+1)*G[j+1] <= ((j+2)*(j+3)+4)*G[j]
                    assert (j+1)**2*norm_square(C[j+1])<=(2*m*u*max(G[:j+1]))**2
                    count+=1
    return count


if __name__=='__main__':
    sine()
    print('coefficient controls',controls(),flush=True)
    total=level=0
    for d in [*range(4,21),0]:
        c,j=cover(d,[Q(0),Q(1) if d else Q(1,20),Q(0),Q(1),Q(0),Q(5)])
        print(d,c,j,flush=True)
        total+=c
        level=max(level,j)
    print('total leaves and maximum depth',total,level)
