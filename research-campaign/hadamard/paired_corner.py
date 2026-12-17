"""OpenAI Codex. Signed corner moments at both exceptional sets."""
from corner_count import rowgroups,subgraphs,complete,Counter,pairs,residual,fill,sums,lru_cache

def transpose(exc,c,X):
    return tuple(tuple(s*t*row[j]for (s,d),row in zip(exc,X))for j,(t,b)in enumerate(c))

def stubs(edges):
    return tuple(sum(e for p,e in zip(pairs,edges) if i in p) for i in range(5))

def signed(exc,edges):
    return tuple(sum(e*exc[a+b-i][0] for (a,b),e in zip(pairs,edges) if i in (a,b)) for i in range(5))

def moment(exc,edges,c,X,cols):
    t=signed(exc,edges)
    for i,(s,d) in enumerate(exc):
        # degree-weighted row sum equals 23*(1+s)-22 +3d+4t
        a=sum(z*b for z,(_,b)in zip(X[i],c))
        a+=sum((2*(col>>i&1)-1)*(2*col.bit_count()-3)for col in cols)
        if s*a!=1+23*s+3*d+4*t[i]:return False
    return True

@lru_cache(None)
def other(c,exc,ordinary,Y):
    out=[]
    for a in range(1<<10):
        e=tuple((a>>i)&1 for i in range(10))
        if any(v>d for v,(s,d)in zip(stubs(e),c)):continue
        r=residual(c,ordinary,Y,sums(c,e))
        if r is None:continue
        for cols in fill(*r):
            if moment(c,e,exc,Y,cols):
                out.append((e,cols))
    return tuple(out)

@lru_cache(None)
def both(exc,ordinary,dual,edges):
    c,od=dual
    out=[]
    for X,cols in complete(exc,dual,edges):
        if not moment(exc,edges,c,X,cols):continue
        Y=transpose(exc,c,X)
        for e,rows in other(c,exc,ordinary,Y):
            out.append((X,cols,e,rows))
    return tuple(out)

def run():
    hist=Counter()
    seen=set()
    for i,exc,ordinary,duals,labels,key in rowgroups():
        groups=subgraphs(labels,key)
        hist[i,'lists']+=1
        for dual in duals:
            for edges in groups:
                seen.add((i,exc,ordinary,dual,edges))
        if any(both(exc,ordinary,d,e) for d in duals for e in groups):
            hist[i,'kept']+=1
    for i,exc,ordinary,d,e in seen:
        count=len(both(exc,ordinary,d,e))
        hist[i,'tests']+=1
        hist[i,'nonempty']+=int(bool(count))
        hist[i,'both']+=count
    assert [hist[i,k] for i in (9,14) for k in ('lists','kept','tests','nonempty','both')]==[
        16565,16540,112,86,1119122,3931,3871,33,30,80922]
    print(hist)

if __name__=='__main__':run()
