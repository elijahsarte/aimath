"""OpenAI Codex. Integrated tail pricing with variable offset disks."""
from edge_credit import Q, N, alpha, key, lru_cache
from math import isqrt


def geometry(thousandths):
    r=Q(thousandths,1000)
    delta=Q('.433')+r
    assert 0<r<=Q('.144')
    assert (Q('.577')+Q('.288'))**2<Q('.75')
    a2=Q('.25')+(delta+r)**2
    A=Q(isqrt(int(a2*10**12))+1,10**6)
    assert A*A>=a2
    return r,delta,A


@lru_cache(None)
def tail(word,thousandths):
    r,delta,A=geometry(thousandths)
    lam=N/(2*A*A)
    factor=min(Q(1),1/(3*delta*lam**2*r*r))
    z=key(word)[1][0]
    z2=(z*z.cc()).lo()
    a=Q(isqrt(int(z2*10**12)),10**6)
    assert a*a<=z2 and 0<a<=1
    candidates=[]
    for j in range(155,200):
        R=Q(j,200)
        cap=R*(alpha.hi()+R**3)/(1+alpha.hi()*R**3)
        if A<R and cap<a:
            M=(1-a*a)*(1+cap)/((1-R*R)*(a-cap))
            candidates.append(M*(A/R)**N/(1-A/R)*factor)
    return min(candidates,default=None)


if __name__=='__main__':
    assert __debug__
    from edge_credit import edges
    from side_disks import tail as uniform
    count=0
    for p,q,w,u,l in edges():
        for v,a in ((w,p),(u,q)):
            if not any(a):continue
            orig=uniform(v)
            better=tail(v,107)
            if orig is not None:
                assert better is not None and 0<=better<orig
                count+=1
    assert count
    print(count)
