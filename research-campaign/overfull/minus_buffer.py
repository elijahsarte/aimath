"""OpenAI Codex. Audit low-degree insertion orders by a reverse edge search."""
from itertools import combinations
from collections import Counter

def order(L,T,missing):
    low=set(range(L))
    vertices=set(range(L,L+T))
    pairs=set(combinations(range(L+T),2))-missing
    tail={e for e in pairs if min(e)<L}
    todo=pairs-tail
    ready=set(i for e in tail for i in e)
    rev=[]
    while todo:
        e=next((e for e in todo if ready.intersection(e)),None)
        assert e is not None
        todo.remove(e)
        rev.append(e)
        ready.update(e)
    for e in reversed(rev):
        pairs.remove(e)
        assert any(set(e).intersection(f) for f in pairs)
    assert pairs==tail and all(low.intersection(e) for e in pairs)
    return len(rev)

def audit():
    stats=Counter()
    for L in range(1,5):
        for T in range(8-L+1):
            if L<=2 and T<5:continue
            n=L+T
            edges=list(combinations(range(n),2))
            d=[1]*L+[2]*T
            marked=set()
            def visit(i):
                v=order(L,T,marked)
                stats['patterns']+=1
                stats['steps']+=v
                for j in range(i,len(edges)):
                    e=edges[j]
                    a,b=e
                    if not d[a] or not d[b]:continue
                    marked.add(e)
                    d[a]-=1
                    d[b]-=1
                    visit(j+1)
                    d[a]+=1
                    d[b]+=1
                    marked.remove(e)
            visit(0)
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
