"""OpenAI Codex — aggregate dual-cut equations."""
from moment_four import good,Counter,spectra,lru_cache


def joint(m,r,K,L,w):
    spec=spectra(tuple(r))
    U=sum(u for d,u in r)
    P=sum(d*u for d,u in r)
    def product(a,b):
        return sum(t[a]*K[j][b]*e for i,t in enumerate(K) for j,e in enumerate(L[i]))
    target=(4*P-2*m, sum(d*(d+u) for d,u in r),
          24*P-U*2*m+4*product(3,4),24*sum(d*d for d,u in r)-4*m*m+4*product(4,4))
    rows=[]
    for (d,u),ct in Counter(w).items():
        v=sorted(y for x,y in w if x)
        if d:v.remove(u)
        lo,hi=sum(v[:d]),sum(v[len(v)-d:])
        values=[23*u-U+4*j-d for j in spec[d,u] if lo<=j<=hi]
        assert values
        rows.extend([[(x,u*x,(d+u)*x,x*x) for x in values]]*ct)
    rows.sort(key=len)
    bounds=[[(0,0)]*4]
    for opts in reversed(rows):
        bounds.append([(a+min(g),b+max(g)) for (a,b),g in zip(bounds[-1],zip(*opts))])
    @lru_cache(None)
    def visit(i,remaining):
        if any(not a<=v<=b for v,(a,b) in zip(remaining,bounds[23-i])):return False
        if i==23:return True
        return any(visit(i+1,tuple(x-y for x,y in zip(remaining,z))) for z in rows[i])
    return visit(0,target)

def passed():
    for data in good():
        if joint(*data):yield data

if __name__=='__main__':
    C=Counter()
    for m,r,K,L,w in passed():
        C[m]+=1
    print(C)
    assert C=={27:263,33:42,28:33,25:25,29:11}
