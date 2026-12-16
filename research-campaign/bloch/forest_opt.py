"""OpenAI Codex. Optimize edge and incident-mask rewards on a sparse graph."""
from itertools import product
from collections import defaultdict


def decompose(edges,vertices):
    graph={v:[] for v in vertices}
    for u,v in edges:
        assert u<v
        graph.setdefault(u,[]).append(v)
        graph.setdefault(v,[]).append(u)
    seen={}
    children=defaultdict(list)
    trees=[]
    for root in sorted(graph):
        if root in seen:continue
        seen[root]=None
        nodes=[root]
        chords=[]
        for u in nodes:
            for v in graph[u]:
                if v not in seen:
                    seen[v]=u
                    children[u].append(v)
                    nodes.append(v)
                elif seen[u]!=v and seen[v]!=u and u<v:
                    chords.append((u,v))
        trees.append((nodes,chords))
    assert sum(len(g)-1+len(c) for g,c in trees)==len(edges)
    return trees,seen,children


def direct(edges,local,chosen):
    hits=defaultdict(set)
    for a,b in chosen:
        hits[a].add(b)
        hits[b].add(a)
    return (sum(edges[e] for e in chosen)+
            sum(row[frozenset(hits[u])] for u,row in local.items()))


def optimum(edges,local):
    trees,parent,kids=decompose(edges,local)
    total=0
    chosen=set()
    def key(u,v):
        return (u,v) if u<v else (v,u)
    for nodes,chords in trees:
        best=None
        for assignment in product((0,1),repeat=len(chords)):
            active={e for e,b in zip(chords,assignment) if b}
            hits=defaultdict(set)
            for a,b in active:
                hits[a].add(b)
                hits[b].add(a)
            dp={}
            for u in reversed(nodes):
                for up in ((0,1) if parent[u] is not None else (0,)):
                    known=hits[u]|({parent[u]} if up else set())
                    def value(bits):
                        near=known|{v for v,b in zip(kids[u],bits) if b}
                        row=local[u][frozenset(near)] if u in local else 0
                        return row+sum(dp[v,b][0]+b*edges[key(u,v)]
                                       for v,b in zip(kids[u],bits))
                    dp[u,up]=max((value(bits),bits) for bits in product((0,1),repeat=len(kids[u])))
            score=dp[nodes[0],0][0]+sum(edges[e] for e in active)
            if best is None or score>best:
                best=score
                for u in nodes:
                    up=int(parent[u] is not None and key(u,parent[u]) in active)
                    active.update(key(u,v) for v,b in zip(kids[u],dp[u,up][1]) if b)
                keep=active
        total+=best
        chosen.update(keep)
    assert direct(edges,local,chosen)==total
    return total,chosen


def subsets(seq):
    for bits in product((0,1),repeat=len(seq)):
        yield frozenset(x for x,b in zip(seq,bits) if b)


if __name__=='__main__':
    assert __debug__
    from random import Random
    from edge_table import index
    random=Random(401)
    edges=index()
    trees,*_=decompose(edges,[])
    assert len(edges)==528 and len(trees)==304
    assert max(len(ns) for ns,cs in trees)==177 and sum(len(cs) for ns,cs in trees)==4
    for _ in range(128):
        es={(i,j):random.randrange(-8,20) for i in range(5)
            for j in range(i+1,5) if random.randrange(2)}
        local={i:{s:random.randrange(-10,16)
                  for s in subsets([a+b-i for a,b in es if i in (a,b)])}
               for i in range(6)}
        assert optimum(es,local)[0]==max(direct(es,local,s) for s in subsets(es))
    print(len(edges),len(trees),128)
