"""OpenAI Codex. Coarse walk check under degree-label compression."""
from degree_label28 import local_lists
from projected_pair28 import cases,project,Counter,product
from math import prod,lcm
from walk_four import graphic
from walk28 import links


def walks(K,L,stats):
    G,rhs,x,N,delta=project(K,L)
    D=tuple(t for t,d,w,u in K)
    scale=lcm(*(24+sign*4*d for t,d,w,u in K for sign in (-1,1)))
    hist=[]
    for i,(t,d,w,u) in enumerate(K):
        opts=[]
        constant=24*x[i]-sum(a*b for a,b in zip(D,x))-N*(4*u-1)
        for rows in local_lists(t,i,d,tuple(L[i]),D):
            f=tuple(constant+4*sum(x[j] for j in r) for r in rows)
            assert sum(f)==0
            norm=sum(y*y for y in f)
            opts.append((norm,rows,f,norm*(scale//(24+4*d)),norm*(scale//(24-4*d))))
        hist.append(opts)
    for vals in product(*hist):
        stats['combinations']+=1
        if not sum(v[3] for v in vals)<=scale*delta<=sum(v[4] for v in vals):continue
        stats['bounds']+=1
        groups,bins=links(tuple(v[:3] for v in vals))
        norm=sum(v[0] for v in vals)
        env=[0,0]
        for (i,j),idx in bins.items():
            a=sorted(groups[k][2]for k in idx)
            b=sorted(groups[k][2]for k in bins[j,i])
            env[1]+=sum(p*q for p,q in zip(a,b))
            env[0]+=sum(p*q for p,q in zip(a,b[::-1]))
        if norm**2>delta*(24*norm+4*env[1]) or 320*delta>24*norm-4*env[0]:continue
        stats['chord']+=1
        if not graphic(K,groups):continue
        stats['graphic']+=1
        yield groups


def audit():
    for i,r,K,vs,ms in cases():
        stats=Counter()
        for L in ms:
            n=sum(1 for g in walks(K,L,stats))
            stats['matrices']+=bool(n)
        print(i,stats,flush=True)

if __name__=='__main__':audit()
