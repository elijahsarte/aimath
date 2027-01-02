"""OpenAI Codex. All 7-vertex 16-edge simple cores with maximum degree five."""
from itertools import combinations
from functools import lru_cache

edges=tuple(combinations(range(7),2))
full=(1<<len(edges))-1

def mask(rows):
    return sum(1<<edges.index(e) for e in rows)

matchings=[mask(t) for t in combinations(edges,3) if len(set(sum(t,())))==6]

@lru_cache(None)
def partition(g):
    if not g:return ()
    first=g&-g
    for m in matchings:
        if first&m and g&m==m:
            tail=partition(g^m)
            if tail is not None:return (m,)+tail

def verify():
    assert __debug__ and len(matchings)==105
    count=0
    deletions=set()
    for absent in combinations(edges,5):
        if len(set(sum(absent,())))!=7:continue
        count+=1
        g=full^mask(absent)
        for i in range(21):
            if not g>>i&1:continue
            h=g^(1<<i)
            parts=partition(h)
            assert parts is not None and len(parts)==5
            rem=h
            for m in parts:
                assert m in matchings and rem&m==m
                rem^=m
            assert not rem
            deletions.add(h)
    assert (count,len(deletions))==(4410,23597)
    all15=set()
    for absent in combinations(edges,6):
        if len(set(sum(absent,())))!=7:continue
        h=full^mask(absent)
        all15.add(h)
        rem=h
        parts=partition(h)
        assert parts is not None and len(parts)==5
        for m in parts:
            assert m in matchings and rem&m==m
            rem^=m
        assert not rem
    assert len(all15)==23604 and deletions<=all15
    assert all(any(all(not (h>>i&1) for i,e in enumerate(edges) if v in e) for v in range(7)) for h in all15-deletions)
    print(len(all15),len(all15-deletions))
    print(count,16*count,len(deletions))

if __name__=='__main__':
    verify()
