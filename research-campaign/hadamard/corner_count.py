"""OpenAI Codex. Signed corner realizations of projected row pair data."""
from corner30 import sides,corners,residual,inputs,contents,json,options,Counter
from corner_fills import fill,pairs,lru_cache
from itertools import combinations

def rowgroups():
    data=list(inputs(30))
    for i,L,rows in json.loads(contents(30)):
        if i not in (9,14):continue
        r,K,b,vs=data[i]
        exc,ordinary=sides(r)
        dual=tuple(sides(w)for w in options(r,K,vs,L,30))
        assert tuple(x for x,d in exc)==(-1,-1,-1,1,1)
        assert all(tuple(x for x,d in c)==(-1,-1,-1,1,1) for c,_ in dual)
        labels=tuple(j for j,(t,d,w,u) in enumerate(K) for _ in range(t))
        ids=tuple(sorted((ix for ix,k in enumerate(labels) if K[k][3]!=1),
                        key=lambda ix:(K[labels[ix]][3],K[labels[ix]][1])))
        assert tuple((K[labels[j]][3]-1,K[labels[j]][1])for j in ids)==exc
        for row in rows:
            key=tuple(tuple(row[j].count(labels[k])for k in ids)for j in ids)
            yield i,exc,ordinary,dual,tuple(labels[j]for j in ids),key

@lru_cache(None)
def subgraphs(labels,key):
    out=[]
    for n in range(1<<10):
        if 2*n.bit_count()!=sum(sum(row[j]for j,x in enumerate(labels)if labels.index(x)==j)for row in key):
            continue
        edges=tuple((n>>i)&1 for i in range(10))
        adj=[[]for _ in labels]
        for (a,b),ok in zip(pairs,edges):
            if ok:
                adj[a].append(labels[b])
                adj[b].append(labels[a])
        if all(tuple(q.count(k)for k in labels)==m for q,m in zip(adj,key)):out.append(edges)
    assert out
    return tuple(out)

def sums(exc,edges):
    signs=[s for s,d in exc]
    return tuple((23+4+3*signs[i]+4+3*signs[j]+signs[i]*signs[j]*(4*e-1))//4
                 for (i,j),e in zip(pairs,edges))

@lru_cache(None)
def complete(exc,dual,edges):
    c,ordinary=dual
    out=[]
    for X in corners(exc,c):
        t=residual(exc,ordinary,X,sums(exc,edges))
        if t is not None:
            for cols in fill(*t):
                out.append((X,cols))
    return tuple(out)

def run():
    hist=Counter()
    seen=set()
    for i,exc,ordinary,duals,labels,key in rowgroups():
        groups=subgraphs(labels,key)
        hist[i,'lists']+=1
        for dual in duals:
            for edges in groups:
                seen.add((i,exc,dual,edges))
        if any(complete(exc,d,e)for d in duals for e in groups):
            hist[i,'kept']+=1
    for i,exc,d,e in seen:
        count=len(complete(exc,d,e))
        hist[i,'tests']+=1
        hist[i,'nonempty']+=int(bool(count))
        hist[i,'fills']+=count
    assert [hist[i,k] for i in (9,14) for k in ('lists','kept','tests','nonempty','fills')]==[
        16565,16540,112,112,5426,3931,3871,33,33,602]
    print(hist)

if __name__=='__main__':run()
