"""OpenAI Codex. Local replacements in the cyclic coloring of an odd shore."""
from itertools import combinations
from collections import Counter

blocks={
    'D': ([2, 0, 0, 2],[(0, 3)],
        [(0, 2, 3), (0, 1, 1), (1, 2, 2), (1, 3, 3), (2, 3, 5), (0, 4, 0), (0, 4, 2), (3, 4, 4), (3, 4, 6)]),
    'ZZ': ([2, 0, 0, 2],[(0, 2), (3, 1)],
        [(0, 3, 3), (0, 1, 1), (2, 3, 5), (0, 4, 0), (0, 4, 2), (3, 4, 4), (3, 4, 6), (1, 2, 2)]),
    'S': ([2, 0, 1],[(0, 2)],
        [(0, 1, 1), (1, 2, 2), (2, 3, 4), (0, 3, 0), (0, 3, 2)]),
    'DZ': ([2, 0, 0, 2, 0, 2],[(0, 3), (5, 1)],
        [(0, 5, 5), (0, 4, 4), (0, 2, 3), (0, 1, 1), (1, 4, 5), (2, 4, 7), (2, 5, 6), (1, 2, 2), (2, 3, 5), (3, 4, 8), (3, 5, 7), (4, 5, 9), (0, 6, 0), (0, 6, 2), (3, 6, 4), (3, 6, 6), (1, 3, 3), (5, 6, 8), (5, 6, 10)]),
    'SZ': ([2, 0, 1, 0, 2],[(0, 2), (4, 1)],
        [(0, 4, 4), (0, 3, 3), (0, 1, 1), (1, 3, 4), (2, 3, 6), (2, 4, 5), (3, 4, 7), (1, 2, 2), (2, 5, 4), (0, 5, 0), (0, 5, 2), (4, 5, 6), (4, 5, 8)]),
    'ZZZ': ([2, 0, 2, 0, 0, 2],[(0, 3), (2, 4), (5, 1)],
        [(0, 5, 5), (0, 4, 4), (0, 2, 3), (0, 1, 1), (1, 4, 5), (2, 5, 7), (3, 5, 6), (1, 3, 3), (2, 3, 5), (3, 4, 7), (4, 5, 9), (0, 6, 0), (0, 6, 2), (2, 6, 4), (2, 6, 6), (1, 2, 2), (5, 6, 8), (5, 6, 10)]),
    'ZQ': ([2, 1, 0, 1],[(0, 2), (1, 3)],
        [(0, 3, 3), (0, 1, 1), (2, 3, 4), (3, 4, 6), (1, 2, 2), (1, 4, 4), (0, 4, 0), (0, 4, 2)]),
}

def verify(p,holes,word):
    m=len(p)
    edges=Counter(combinations(range(m),2))
    for i,j in holes:
        edge=tuple(sorted((i,j)))
        assert edges.pop(edge)==1
    edges.update((i,m) for i,a in enumerate(p) for _ in range(a))
    assert Counter((i,j) for i,j,c in word)==edges
    allowed=[set(range(i,i+m)) for i in range(m)]+[set(range(0,2*m,2))]
    for i,j,c in word:
        for v in (i,j):
            assert c in allowed[v]
            allowed[v].remove(c)
    assert not allowed[m]

def test():
    kinds={(2,2):'D',(1,2):'S',(0,2):'Z',(1,1):'Q'}
    for key,(p,holes,word) in blocks.items():
        assert sum(p)==len(p) and set(p)<=set(range(3))
        covered=[x for e in holes for x in e]
        assert len(set(covered))==len(covered)
        assert all(i in covered or v==0 for i,v in enumerate(p))
        assert [kinds[tuple(sorted((p[i],p[j])))] for i,j in holes]==list(key)
        verify(p,holes,word)
    assert set(blocks)=={'D','S','ZZ','ZZZ','DZ','SZ','ZQ'}
    print('verified',len(blocks),'blocks')

if __name__=='__main__':
    assert __debug__
    test()
