"""OpenAI Codex. Pair full directed walk signatures for 27 edges."""
from dual27 import solve,row_signature
from dual_walk27 import profiles,matrices,lists,label,Counter,lru_cache,product
from math import lcm


def values(D,L):
    G=[[4*L[i][j]-a*b+(24*a+(a==0))*(i==j)for j,b in enumerate(D)]for i,a in enumerate(D)]
    rhs=[a*(4*label(i)-1)for i,a in enumerate(D)]
    x,N=solve(G,rhs)
    scale=lcm(*(n*(24+s*i) for i,n in enumerate(D)if n for s in (-4,4)))
    delta=scale*N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    choices=[]
    for i,t in enumerate(D):
        if not t:continue
        sigma=sum(a*b for a,b in zip(L[i],x))
        opts=set()
        for rows in lists(D,i,tuple(L[i])):
            norm=16*(t*sum(sum(x[j]for j in r)**2 for r in rows)-sigma*sigma)
            lo=norm*(scale//(t*(24+4*i)))
            hi=norm*(scale//(t*(24-4*i)))
            if lo>delta:continue
            y=[23*label(i)+9-i+4*sum(label(j) for j in r)for r in rows]
            cb=[24*i-54+4*sum(r)for r in rows]
            opts.add((lo,hi,sum(a*a for a in y),sum(a*b for a,b in zip(y,cb))))
        choices.append(opts)
    for comb in product(*choices):
        if sum(a[0]for a in comb)<=delta<=sum(a[1]for a in comb):
            yield sum(a[2]for a in comb),sum(a[3]for a in comb)


@lru_cache(None)
def table(D):
    return {(sig,y2,ycb)for sig,L in matrices(D)for y2,ycb in values(D,L)}


def key(K,g):
    rd=[24*K[i][4]-54+4*sum(K[j][4]for j in r)for i,r,_ in g]
    x=[23*K[i][3]+9+4*sum(K[j][3]for j in r)-K[i][4]for i,r,_ in g]
    return (row_signature(K,g),sum(K[i][4]*w for (i,r,_),w in zip(g,rd)),
            sum(a*b for a,b in zip(x,rd)))


def good(K,g,w):
    ct=Counter(i for i,_ in w)
    D=tuple(ct[i]for i in range(6))
    assert D in profiles and sum(D)==23
    return key(K,g) in table(D)


if __name__=='__main__':
    for D in profiles:
        T=table(D)
        print(D,len(T),len({z[0]for z in T}),flush=True)
