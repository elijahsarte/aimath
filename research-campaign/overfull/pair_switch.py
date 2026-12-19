"""OpenAI Codex. Test the two-trail obstruction on the Petersen graph."""
from collections import Counter
from itertools import combinations

def colorings(edges):
    free=[set(range(3)) for _ in range(10)]
    word=[]
    def visit():
        if len(word)==len(edges):
            yield tuple(word)
            return
        i,j=edges[len(word)]
        for c in sorted(free[i]&free[j]):
            free[i].remove(c)
            free[j].remove(c)
            word.append(c)
            yield from visit()
            word.pop()
            free[i].add(c)
            free[j].add(c)
    yield from visit()

def audit():
    edges=[(i,(i+1)%5) for i in range(5)]
    edges+=[(i,i+5) for i in range(5)]
    edges+=[(5+i,5+(i+2)%5) for i in range(5)]
    assert len(set(map(frozenset,edges)))==15
    assert all(sum(i in e for e in edges)==3 for i in range(10))
    assert not list(colorings(edges))
    counts=Counter()
    for a,b in ((0,1),(0,2)):
        V=set(range(10))-{a,b}
        core=[e for e in edges if set(e)<=V]
        leaves={i:{u+v-i for u,v in edges if i in (u,v)}&V for i in (a,b)}
        plus=leaves[a]-leaves[b]
        minus=leaves[b]-leaves[a]
        middle=leaves[a]&leaves[b]
        assert len(plus)==len(minus)==2
        for word in colorings(core):
            counts[a,b,'all']+=1
            if max(word.count(c) for c in range(3))-min(word.count(c) for c in range(3))>1:continue
            counts[a,b,'balanced']+=1
            missing={c:V-set(v for e,d in zip(core,word) if c==d for v in e) for c in range(3)}
            aux=[(c,P) for c,P in missing.items() if P]
            assert all(len(P)==2 for c,P in aux)
            paths=[]
            for pair in (plus,minus):
                path=[c for c,P in aux if P&pair]
                assert set.union(*(missing[c] for c in path))==pair|(middle if len(path)>1 else set())
                paths.append(path)
            assert sorted(paths[0]+paths[1])==sorted(c for c,P in aux)
            for i in paths[0]:
                for j in paths[1]:
                    seen=set(missing[i])
                    for _ in range(len(V)):
                        for e,c in zip(core,word):
                            if c in (i,j) and seen.intersection(e):seen.update(e)
                    assert seen.isdisjoint(missing[j])
                    counts[a,b,'blocked']+=1
    print(counts)
    return counts

if __name__=='__main__':
    assert __debug__
    audit()
