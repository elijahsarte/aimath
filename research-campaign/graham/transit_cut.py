"""OpenAI Codex. Simulate the extracted transit network, including shared sources."""
from collections import Counter
from itertools import product, pairwise

def check(lengths, sources):
    def path(start,end,name,n):
        return [start]+[(name,i) for i in range(n)]+[end]
    prefixes=[path(x,'v',i,l) for i,(x,l) in enumerate(zip(sources,lengths))]
    branches=[path('v','Z',i+4,l) for i,l in enumerate(lengths[4:6])]
    tail=path('Z','r',6,lengths[6])
    paths=prefixes+branches+[tail]
    sites=set().union(*paths)
    edges={edge for p in paths for edge in pairwise(p)}
    def walk(row,p):
        for x,y in pairwise(p):
            assert (x,y) in edges and row[x]>=2
            row[x]-=2
            row[y]+=1
    def lift(x):
        assert D[x]>=2
        D[x]-=2
        T[x]+=1
    for u in (sites-{'r'})|{'external'}:
        D=Counter(sites-{'Z','r'})
        T=Counter(sites-{'r',u})
        D.update(sources*2)
        for p in prefixes[:3]:
            walk(D,p)
        if u in tail[1:-1]:
            for p in branches:
                walk(D,p)
            j=tail.index(u)
            walk(D,tail[:j+1])
            lift(u)
            lift(sources[3])
            walk(T,prefixes[3])
            walk(T,branches[0])
            walk(T,tail[:j+1])
            walk(T,tail[j:])
        else:
            lift('v')
            lift('v')
            if u=='Z':
                lift(sources[3])
                walk(T,prefixes[3])
                for p in branches:
                    walk(T,p)
            else:
                walk(T,next(p for p in branches if u not in p[1:-1]))
            walk(T,tail)
        assert T['r']==1
    return len(sites)

def partitions(xs=()):
    if len(xs)==4:
        yield xs
        return
    for x in range(max(xs,default=-1)+2):
        yield from partitions(xs+(x,))

if __name__=='__main__':
    assert __debug__
    print(sum(check(ls,xs) for xs in partitions() for ls in product(range(3),repeat=7)))
