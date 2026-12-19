"""OpenAI Codex. A forced pair of repeated colors at a four-edge cut."""
from itertools import combinations

def check():
    # Round-robin one-factorization on 0..5. Two edges meeting 5
    # are replaced by pairs of edges to distinct exterior leaves.
    colors=[]
    for i in range(5):
        group=[((i-j)%5,(i+j)%5) for j in (1,2)]
        group+=([(5,7+2*i),(i,8+2*i)] if i<2 else [(5,i)])
        assert len({x for e in group for x in e})==2*len(group)
        colors.extend(group)
    edges={tuple(sorted(e)) for e in colors}
    assert len(edges)==len(colors)==17
    assert {e for e in edges if e[1]<7}==set(combinations(range(6),2))-{(0,5),(1,5)}
    cut=[e for e in edges if e[0]<7<=e[1]]
    assert len(cut)==4 and len(set(x for x,_ in cut))==3
    assert max(sum(i in e for e in edges) for i in range(14))==5
    for n in range(1,15,2):
        for s in combinations(range(14),n):
            assert sum(i in s and j in s for i,j in edges)<=5*(n//2)
    assert 13+len(cut)-15==2
    print('odd sets',2**13,'excess',2)

if __name__=='__main__':
    assert __debug__
    check()
