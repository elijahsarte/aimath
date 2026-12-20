"""OpenAI Codex. Stream moment-adapted polynomial certificates."""
from triangle_vertex_pair import check, cache, Counter, unit, comb, exp_lower
from math import isqrt,lcm

N=31
Z=1200
scale=200
den=lcm(*range(1,N+1))*Z**N
weights=[0]+[(-1)**(j+1)*(den//(j*Z**j)) for j in range(1,N+1)]
assert all(abs(weights[j])*j*Z**j==den for j in range(1,N+1))

def moments(d,h,t,f):
    return [1,0,d*scale**2,2*t*scale**3,(d*d-d+h+2*f)*scale**4]

def contact(m,k):
    # A proposal only. Positive definiteness and real roots are unnecessary.
    c=[6*k*x-y for x,y in zip(m,m[1:])]
    a,b,u,v=c
    D=a*u-b*b
    if D<=0:return None
    p=b*u-a*v
    q=b*v-u*u
    disc=p*p-4*q*D
    if disc<=0:return None
    root=isqrt(disc)
    i=(-p-root)//(2*D)
    j=(-p+root)//(2*D)
    if -Z<i<j<6*k:return i,j

@cache
def hermite(i,j,k):
    assert -Z<i<j<6*k<Z
    # Divide the order-31 Taylor polynomial by (x-i)^2 (x-j)^2 (x-6k).
    fac=[1]
    for r in (i,i,j,j,6*k):
        fac=[x-r*y for x,y in zip([0]+fac,fac+[0])]
    assert len(fac)==6 and fac[-1]==1
    coeff=weights.copy()
    for p in range(N,4,-1):
        for l in range(5):coeff[p-5+l]-=coeff[p]*fac[l]
        coeff[p]=0
    for x in (i,j,6*k):
        assert sum((y-z)*x**s for s,(y,z) in enumerate(zip(weights,coeff)))==0
        if x!=6*k:
            assert sum(s*(y-z)*x**(s-1) for s,(y,z) in enumerate(zip(weights,coeff)) if s)==0
    return coeff[:5]

@cache
def bounds(d,h,t,k):
    if not d:return [(0,0)]
    m=moments(d,h,t,0)
    proposals={(-324,228),(-396,180),(-480,168),(-480,120),(-552,120)}
    for f in (0,1,2,3,4):
        z=contact(moments(d,h,t,f),k)
        if z:proposals.add(z)
    out=[]
    for i,j in proposals:
        p=hermite(i,j,k)
        u=sum(x*y for x,y in zip(m,p))
        slope=p[4]*2*scale**4
        out.append(((unit*u+den-1)//den, (unit*slope+den-1)//den))
    return out

@cache
def table(d,h,k,mu):
    return [min(x for x,g in bounds(d,h,t,k) if d<=1 or g<=-mu)
            for t in range(comb(d,2)+1)]

@cache
def cap(d,h,k,mu,la):
    return max(x-t*la for t,x in enumerate(table(d,h,k,mu)))

def adapt(K,row,F,k):
    budget=[]
    dh=Counter((len(v),sum(K[j][1] for j in v))for v in row)
    for mu0 in ((0,260,288,310) if F else (0,)):
        mu=mu0*10**6
        lo=3100
        hi=3800
        def test(t):
            la=t*10**6
            return sum(w*cap(d,h,k,mu,la) for (d,h),w in dh.items())+15*la-4*F*mu
        while hi>lo:
            mid=(lo+hi)//2
            if test(mid)<test(mid+1):hi=mid
            else:lo=mid+1
        budget.append(test(lo))
    return exp_lower(min(budget))

if __name__=='__main__':
    assert __debug__
    for i in (9,14):check(i, adapt)
