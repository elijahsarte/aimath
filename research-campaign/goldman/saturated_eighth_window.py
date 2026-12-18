"""OpenAI Codex. Exact budgets with an optimized radial split."""
from fractions import Fraction as Q
from math import comb,factorial
from saturated_kernel import size,rows
from saturated_split import lower

u=Q(1,9)
v=Q(112,1000)
M=Q(409,100)
r=Q(9998,10000)
rho=Q(2,100)
b=Q(134,1000)
phase=Q(14,100)*b*Q(101,100)/Q(935,1000)

def radius():
    a=Q(9,10)
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert Q(73,100)**2>Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    R=Q(9993,10000)
    assert (Q(38,1000))**2>1-R*R
    multiplier=Q(414,100)
    assert (1+a+Q(38,1000)*Q(73,100))**2<multiplier*a
    cap=Q(882,100)
    assert 2*multiplier<cap
    assert (2*cap-4*multiplier*Q(103,100))*41 >= cap+Q(140,42)
    d=Q(35,41)
    nxt=Q(103,4100)
    for k in range(40,1,-1):
        alpha=(cap*(2*k-1)-4*d-(4 if k==2 else 0))/(4*multiplier*k*k-(16 if k==2 else 0))
        base=Q(k-1,k*k)
        assert alpha>=nxt and alpha>base
        nxt=alpha
        d=alpha*base/(alpha-base)

def direct():
    points=[Q(i,10000) for i in (9690,9790,9900,9980,9993,9998)]
    assert size(u,u=u)<(1-points[0])/(1+points[0])
    for R,X,m in zip(points,points[1:],[Q(i,1000) for i in (935,951,970,989,994)]):
        w=u/m
        assert size(w,u=u)<b*b and b*b*(1-R*R)<(R-m)**2
        assert Q(101,100)**2*(1-b*b*(1-R*R)/m**2)>1
        assert size(w,phase=True,u=u)<Q(14,100)**2
        cap=Q(882,100) if X==r else Q(19,2)
        top=(cap-1-R*R)/(4*R*R)
        beta=Q(455,100)
        corr=lower(R)
        def cubic(t):
            return (6+18*t+corr-beta/8*(4*R*R*t+1+R*R-Q(16,100))**2)/(6*R**3)
        def bound(t):
            return (2-u)*w*t+(3-2*u)*w*w*cubic(t)
        # The upper branch is increasing up to the cutoff, including the cubic term.
        slope=(18-beta*R*R*(4*R*R*top+1+R*R-Q(16,100)))/(6*R**3)
        assert (2-u)*w+(3-2*u)*w*w*slope>0
        price=max((2-u)*w*top,bound(top),(3-2*u)*w*w/R**3)
        gap=(1-b*b)/2-price-phase
        assert gap>0 and size(w,4,u=u)<gap*gap*(1-X*X)
        print('radius, available and required tail (squared)',*(float(z) for z in (R,gap*gap,size(w,4,u=u)/(1-X*X))))

def kernel():
    assert (1-r*r)<rho**2 and u/(r-b*rho)<v
    assert (Q(19,2)-1-r*r)/(4*r*r)*2*v<Q(43,100)
    for d in range(4):
        l=16
        e=Q(3,4)*l*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        assert Q(l+1,l)*2*v*Q(l+d+1,l-d)<Q(1,2)
        assert 2*e<Q(1,5000)
    cap=Q(401,1000)
    bound=Q(511,1000)
    neg=Q(130,1000)
    print('max low row',float(max(rows(k,v,M,cap,bound,neg,85) for k in range(3,16))))
    err=Q(76,1000)*rho/Q(32,1000)
    loss=bound-neg+3*Q(16,1000)**2+err+Q(25,10000)+phase
    assert 2*loss+b*b<1
    print('margin',float(1-2*loss-b*b))

if __name__=='__main__':
    assert __debug__
    radius()
    direct()
    kernel()
