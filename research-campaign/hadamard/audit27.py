"""OpenAI Codex. Independent checks of reverse residual scaling."""
from reverse27 import profiles,matrices,choices,solve,lcm,label,lists,product


def audit(D,L):
    G=[[4*L[i][j]-a*b+(24*a+(a==0))*(i==j)for j,b in enumerate(D)]for i,a in enumerate(D)]
    rhs=[a*(4*label(i)-1)for i,a in enumerate(D)]
    x,N=solve(G,rhs)
    scale=lcm(*(n for n in D if n))
    delta=scale**2*N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    opts=[]
    for i,t in enumerate(D):
        if not t: continue
        group=[]
        constant=24*x[i]-sum(a*b for a,b in zip(x,D))-N*(4*label(i)-1)
        for rows in lists(D,i,tuple(L[i])):
            residual=[constant+4*sum(x[j] for j in r) for r in rows]
            assert sum(residual)==0
            group.append(scale**2*sum(v*v for v in residual))
        opts.append(group)
    n=sum(12*delta<=sum(v)<=36*delta for v in product(*opts))
    assert n==sum(1 for _ in choices(D,L))
    return n


if __name__=='__main__':
    for D in reversed(profiles):
        if D[4]+D[5]!=1:continue
        result=sum(audit(D,L)for sig,L in matrices(D))
        print(D,result,flush=True)
        assert result=={(4,0,4,14,1,0):89,(3,1,5,13,1,0):334,
                        (3,1,6,12,0,1):3142,(2,2,7,11,0,1):6611}[D]
