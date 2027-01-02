"""OpenAI Codex. Condition residual low-degree vertices in difficult hub patterns."""
from price_hubs import patterns
from itertools import combinations
from collections import Counter

def stars(counts,e,parts):
    a=[4,4]
    edges=[(0,1)] if e else []
    for degree,(n,(i,j,k)) in enumerate(zip(counts,parts)):
        for num,neighbors in [(n-i-j-k,()),(i,(0,)),(j,(1,)),(k,(0,1))]:
            for _ in range(num):
                edges.extend((h,len(a)) for h in neighbors)
                a.append(degree)
    return a,edges

def positive(d,edges,t):
    m=sum(d)//2
    assert 2*m==sum(d) and m+len(edges)==30
    if not m: m=1  # zero residual, rank correction vanishes
    M=[[4000000*x*y-1000000*m for y in d] for x in d]
    for i,x in enumerate(d):
        M[i][i]+=m*(24000000-t-4000000*x)
    for i,j in edges:
        M[i][j]+=4000000*m
        M[j][i]+=4000000*m
    prev=1
    for k,row in enumerate(M):
        pivot=row[k]
        if pivot<=0:return False
        for i in range(k+1,len(M)):
            w=M[i]
            for j in range(k+1,i+1):
                w[j],r=divmod(pivot*w[j]-w[k]*M[j][k],prev)
                assert not r
        prev=pivot
    return True

def visit(a,edges,t,stats,depth=0,collect=None,exhaust=False,tail=None,prune=positive):
    d=a.copy()
    for i,j in edges:
        d[i]-=1
        d[j]-=1
    assert min(d)>=0
    if t is None:
        assert exhaust and collect is not None and tail is None
    elif prune(d,edges,t):
        stats[depth]+=1
        return True
    opts=[i for i,x in enumerate(d) if 0<x<3]
    if tail is not None and not opts:
        assert exhaust and collect is None
        return tail(a,d,edges)
    if exhaust and not opts and any(d):
        assert collect is not None
        opts=[i for i,x in enumerate(d) if x]
        assert all(d[i]==3 for i in opts)
    if not opts:
        if collect is not None:
            assert not any(d)
            collect.append(tuple(edges))
            return True
        active=[i for i,x in enumerate(d) if x]
        n=len(active)
        if n:
            assert all(d[i]==3 for i in active) and n%2==0
            if n<4:
                stats['impossible']+=1
                return True
            edges=edges+[(i,active[j-1]) for j,i in enumerate(active)]
            edges.extend(zip(active[:n//2],active[n//2:]))
            assert not positive([0]*23,edges,t)
        assert [sum(i in pair for pair in edges) for i in range(23)]==a
        assert len(set(tuple(sorted(z)) for z in edges))==30
        assert all(i!=j for i,j in edges)
        stats['witness']=tuple(edges)
        return False
    i=min(opts,key=lambda j:(a[j]==3,d[j]))
    active=[j for j,x in enumerate(d) if i!=j and x and (i,j) not in edges and (j,i) not in edges]
    # Vertices with identical degree and identical fixed neighbors can be exchanged.
    def sig(j):
        return a[j],tuple(sorted(x+y-j for x,y in edges if j in (x,y)))
    seen=set()
    for choice in combinations(active,d[i]):
        key=tuple(sorted(map(sig,choice)))
        if key in seen:continue
        seen.add(key)
        if not visit(a,edges+[(i,j) for j in choice],t,stats,depth+1,collect,exhaust,tail,prune):return False
    return True

def run(c,t,collect=None,exhaust=False,tail=None,prune=positive):
    stats=Counter()
    for e in (0,1):
        for p in patterns(c,4-e):
            a,edges=stars(c,e,p)
            assert len(a)==23 and sum(a)==60
            if not visit(a,edges,t,stats,collect=collect,exhaust=exhaust,tail=tail,prune=prune):return False,stats,p
    return True,stats,None

if __name__=='__main__':
    assert __debug__
    from price_shift import inputs
    records=list(inputs(30))
    for i,c,t,total in [(9,(0,4,3,14),9672241,315),(14,(1,3,2,15),9701081,195)]:
        degrees=Counter(dict(enumerate(c+(2,))))
        assert Counter(x for x,_ in records[i][0])==degrees
        assert sum(1 for e in (0,1) for _ in patterns(c,4-e))==total
        ok,stats,_=run(c,t)
        assert ok
        print('PASS',i,t,stats)
        ok,failure,_=run(c,t+1)
        assert not ok
        edges=failure['witness']
        assert Counter(sum(j in pair for pair in edges) for j in range(23))==degrees
        assert positive([0]*23,edges,t) and not positive([0]*23,edges,t+1)
        print('upper witness',i,edges)
