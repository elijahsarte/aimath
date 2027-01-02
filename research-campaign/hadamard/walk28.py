"""OpenAI Codex — refinement at the first unassigned layer."""
from collision import cross,Counter, product, comb, solve
from functools import lru_cache

def sources():
    seen=[]
    for a,b in cross():
        if a in seen:continue
        yield a
        seen.append(a)

@lru_cache(None)
def splits(t,i,d,counts,sizes):
    if d==0:return [((),)*t]
    idx=[j for j,c in enumerate(counts) if c]
    opts=[p for p in comb(idx,d) if all(p.count(j)<=min(counts[j],sizes[j]-(j==i)) for j in set(p))]
    out=[]
    def rec(m,t,counts,val):
        if not t:
            out.append(val);return
        for j in range(m,len(opts)):
            o=opts[j]
            c=list(counts)
            for z in o:c[z]-=1
            if min(c)>=0:rec(j,t-1,c,val+(o,))
    rec(0,t,counts,())
    return out

def check(data):
    classes,sizes,L=data
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,a in enumerate(sizes)] for i,t in enumerate(sizes)]
    rhs=[3*t for t in sizes[:-1]]+[7]
    x,N=solve(G,rhs)
    delta=23*N-sum(i*j for i,j in zip(x,rhs))
    scale=360360
    ds=scale*scale*delta*N
    hist=[]
    n=len(classes)
    for i,(t,d,c,s) in enumerate(classes):
        sigma=sum(L[i][j]*x[j] for j in range(n))
        opts=[]
        for rows in splits(t,i,d,tuple(L[i][:n]),tuple(sizes[:n])):
            f=tuple(4*(scale*sum(x[j] for j in row)-scale*sigma//t) for row in rows)
            opts.append((sum(y*y for y in f),rows,f))
        hist.append(opts)
    for vals in product(*hist):
        norm=sum(y[0] for y in vals)
        if 12*ds<=norm<=36*ds:yield vals


def links(vals):
    groups=[]
    for i,(norm,rows,f) in enumerate(vals):
        for row,x in zip(rows,f):groups.append((i,row,x))
    bins={}
    for v,(i,row,x) in enumerate(groups):
        for j in row:bins.setdefault((i,j),[]).append(v)
    return groups,bins

def sharper(data,vals):
    groups,bins=links(vals)
    norm=sum(v[0] for v in vals)
    if not norm:return True
    env=[0,0]
    for (i,j),idx in bins.items():
        x=sorted(groups[k][2]for k in idx)
        y=sorted(groups[k][2]for k in bins[j,i])
        env[1]+=sum(p*q for p,q in zip(x,y))
        env[0]+=sum(p*q for p,q in zip(x,y[::-1]))
    classes,sizes,L=data
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,a in enumerate(sizes)] for i,t in enumerate(sizes)]
    rhs=[3*t for t in sizes[:-1]]+[7]
    x,N=solve(G,rhs)
    delta=23*N-sum(i*j for i,j in zip(x,rhs))
    ds=360360**2*delta*N
    return norm**2<=ds*(24*norm+4*env[1]) and 8*40*ds<=24*norm-4*env[0]

