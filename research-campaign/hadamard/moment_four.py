"""OpenAI Codex — exact cut signatures on both axes."""
from dual_four import candidates, lru_cache, Counter


@lru_cache(None)
def spectra(r):
    V=sum(u for d,u in r)
    m=sum(d for d,u in r)//2
    vals={(0,0,0)}
    for d,u in r:
        vals.update([(n+1,x+u,y+d) for n,x,y in vals])
    out={}
    for n,x,y in vals:
        if (n-11)%2:continue
        u=(n-11)//2
        d=2*x-V-u
        if d<0 or d>22:continue
        z=2*y-2*m-23*u+V+d
        if z%4:continue
        out.setdefault((d,u),set()).add(z//4)
    return out


def rowok(K,L,spec):
    for i,(k,_,__,u,d) in enumerate(K):
        if (d,u) not in spec:return False
        vals=spec[d,u]
        need=sum(a*t[3] for a,t in zip(L[i],K))
        nbr=sorted(t[3] for a,t in zip(L[i],K) for _ in range(a))
        lo,hi=sum(nbr[:d]),sum(nbr[len(nbr)-d:])
        viable=[a for a in vals if lo<=a<=hi]
        if not viable or k*min(viable)>need or k*max(viable)<need:return False
    return True


def colok(r,w):
    spec=spectra(tuple(r))
    S=sum((d+u)**2 for d,u in r)-24*sum(u*u for d,u in r)+sum(u for d,u in r)**2
    if S%4:return False
    P=0
    U=sum(d*u for d,u in r)
    target=0
    for d,u in w:
        if (d,u) not in spec:return False
        v=sorted(y for x,y in w if x)
        if d:v.remove(u)
        if len(v)<d:return False
        lo,hi=sum(v[:d]),sum(v[len(v)-d:])
        choices=[j for j in spec[d,u] if lo<=j<=hi]
        if not choices:return False
        P+=min(u*j for j in choices)
        target+=max(u*j for j in choices)
    return P<=S//4<=target

def good():
    for m,r,K,L,ws in candidates():
        for v in ws:
            w=tuple((d,u) for u,d in v)
            if colok(r,w) and rowok(K,L,spectra(w)):
                yield m,r,K,L,w

if __name__=='__main__':
    C=Counter()
    for m,r,K,L,w in good():
        C[m]+=1
    print(C,spectra.cache_info())
    assert C=={27:280,33:63,28:44,25:25,29:12,35:2}
