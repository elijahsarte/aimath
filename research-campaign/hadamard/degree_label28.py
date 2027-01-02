"""OpenAI Codex. Degree and signed row label compression before fixing stars."""
from collections import Counter
from itertools import product,combinations_with_replacement
from functools import lru_cache
from math import floor,ceil,lcm
from two_four import profiles,states,vectors,loss,dual
from residual_four import patterns
from shape_four import solve


def inputs(m):
    for profile in profiles(2):
        if sum(i*t for i,t in enumerate(profile))!=2*m: continue
        for _,h,compressed in states(profile):
            if h!=m:continue
            for groups in product(*(vectors(t,c,s,(i+m)%2) for i,(t,(c,s)) in enumerate(zip(profile,compressed)))):
                rows=tuple((i,u)for i,us in enumerate(groups)for u in us)
                surplus,minimum,q,mean=loss(m,rows)
                if 5*surplus<minimum:continue
                vs=tuple(dual(m,rows))
                if not vs:continue
                scale=lcm(mean.denominator,*(v.denominator for v in q))
                K=tuple(sorted((n,i,k,u) for (i,u,k),n in Counter(
                    (i,u,int(x*scale)) for (i,u),x in zip(rows,q)).items()))
                budget=surplus*scale**2
                yield rows,K,(int(mean*scale),ceil(budget),floor(5*budget)),vs


def projected(K,L):
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,(a,*_) in enumerate(K)] for i,(t,*_) in enumerate(K)]
    rhs=[t*(4*u-1) for t,d,w,u in K]
    x,N=solve(G,rhs)
    delta=N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    if delta<0:return False
    scale=lcm(*(t*(24+sgn*4*d) for t,d,w,u in K for sgn in (-1,1)))
    lo=hi=0
    for i,(t,d,w,u) in enumerate(K):
        if t<2 or not d:continue
        stubs=sorted(v for v,n in zip(x,L[i]) for _ in range(n))
        assert len(stubs)==t*d
        top=sum(sum(stubs[j:j+d])**2 for j in range(0,len(stubs),d))
        tot=sum(stubs)**2
        bot=(tot+t-1)//t
        if d==1:bot=top
        if d==2:bot=sum((stubs[j]+stubs[-j-1])**2 for j in range(t))
        lo+=16*(bot*t-tot)*(scale//(t*(24+4*d)))
        hi+=16*(top*t-tot)*(scale//(t*(24-4*d)))
    return lo<=scale*delta<=hi


def survivors(K,budget,stats):
    for p in patterns(K,energy_window=budget):
        stats['energy']+=1
        L=[[0]*len(K) for _ in K]
        for i,j,n in p:
            L[i][j]+=n
            L[j][i]+=n
        if projected(K,L):
            stats['projected']+=1
            yield L


@lru_cache(maxsize=2048)
def local_lists(t,i,d,counts,D):
    if d==0:
        assert not any(counts)
        return [((),)*t]
    order=sorted((j for j,c in enumerate(counts) if c),key=counts.__getitem__)
    opts=[r for r in combinations_with_replacement(order,d)
          if all(r.count(j)<=min(counts[j],D[j]-(i==j)) for j in set(r))]
    def visit(left,first,stock):
        if not left:
            assert not any(stock)
            yield ()
            return
        j=next(j for j in order if stock[j])
        for k in range(first,len(opts)):
            r=opts[k]
            if r[0]!=j:continue
            rem=list(stock)
            for v in r:rem[v]-=1
            if min(rem)<0:continue
            for tail in visit(left-1,k,rem):
                yield (r,)+tail
    return list(visit(t,0,counts))


def degree_bounds(K,L):
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,(a,*_) in enumerate(K)] for i,(t,*_) in enumerate(K)]
    rhs=[t*(4*u-1) for t,d,w,u in K]
    x,N=solve(G,rhs)
    D=tuple(t for t,d,w,u in K)
    scale=lcm(*(24+sgn*4*d for t,d,w,u in K for sgn in (-1,1)))
    delta=scale*N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    bounds=[(0,0)]
    for i,(t,d,w,u) in enumerate(K):
        hist=set()
        constant=24*x[i]-sum(a*b for a,b in zip(D,x))-N*(4*u-1)
        for rows in local_lists(t,i,d,tuple(L[i]),D):
            residual=[constant+4*sum(x[j] for j in r) for r in rows]
            assert sum(residual)==0
            norm=sum(y*y for y in residual)
            hist.add((norm*(scale//(24+4*d)),norm*(scale//(24-4*d))))
        frontier={}
        for a,b in bounds:
            for g,h in hist:
                if a+g<=delta:
                    frontier[a+g]=max(frontier.get(a+g,0),b+h)
        bounds=list(frontier.items())
        if not bounds:return False
    return any(hi>=delta for lo,hi in bounds)


def audit():
    counter=Counter()
    for i,(rows,K,budget,vs) in enumerate(inputs(28)):
        stats=Counter()
        for L in survivors(K,budget,stats):
            if degree_bounds(K,L):stats['refined']+=1
        print(i,Counter(rows),stats,flush=True)
        counter.update(stats)
    print(counter,flush=True)


if __name__=='__main__':audit()
