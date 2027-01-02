"""OpenAI Codex. Transport a correction certificate to new strip amplitudes."""
from math import isqrt
from itertools import product
from edge_credit import Q,labels,tensor
from local_price import M
from kink_reprice import W
from log_cap import cap

candidate=[0,6356,9380,7247,1124,3420,3132,-1223]
scale=Q('1.03823')
C=Q('1.025')

def root(a,upper):
    assert a>=0
    s=10**25
    q=isqrt(int(a*s*s))
    assert Q(q,s)**2<=a<Q(q+1,s)**2
    return Q(q+int(upper),s)

def bound(old,new,m):
    intervals=[]
    for j,(u,v) in enumerate(zip(old,new)):
        base=int(j<2)
        intervals.append((v.lo()-base-m*(u.hi()-base),v.hi()-base-m*(u.lo()-base)))
    (a,A),(b,B),(c,D)=intervals
    tr=max(abs(a+b),abs(A+B))/2
    diff=max(abs(a-B),abs(A-b))/2
    return tr+root(diff**2+max(abs(c),abs(D))**2,True)

def transport(old_price,new=candidate,m=scale):
    pats=set()
    for row in labels().values():pats.update(product(*(t|{0} for t in row)))
    assert len(pats)==106 and m>0
    delta=[Q(0)]*len(W)
    change=Q(0)
    for p in pats:
        if not any(p):continue
        a=tensor(W,p)
        b=tensor(new,p)
        assert (a[0]+a[1]).hi()<=C+1/C and (b[0]+b[1]).hi()<=C+1/C
        change=max(change,bound(a,b,Q(1)))
        weight=sum(Q(W[abs(j)],10**6)**2 for j in p)
        ratio=bound(a,b,m)**2/weight
        for j in p:
            if j:delta[abs(j)]=max(delta[abs(j)],ratio)
    D=6*sum(delta[j]*Q(W[j],10**6)**2*Q(M[j],10**9) for j in range(1,len(W)))
    diff=m*root(old_price,False)-root(C*D,True)
    assert diff>0
    print('metric and dual perturbation',float(change),float(root(C*D,True)),flush=True)
    return diff**2/(1+C*change)


if __name__=='__main__':
    assert __debug__
    from direct_price import signed_direct
    old=Q('.000001594628711')+Q('.000000003088036')
    price=transport(old)
    direct=signed_direct(candidate)
    assert price > Q('.000001715740333')
    assert cap(direct+price) < Q('.471856235199')
    print(float(price),float(direct+price),float(cap(direct+price)),flush=True)
