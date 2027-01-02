"""OpenAI Codex. Six-hole support count and the last two-layer routing."""
from itertools import combinations

def audit():
    tested=forced=0
    for size in range(1,5):
        sources=set(range(size))
        sites=sources|set('refgyabz')
        for holes in combinations(sites,6):
            H=set(holes)
            if not set('rfgz')<=H or not H&set('ye'):
                continue
            tested+=1
            if sources-H and set('ab')-H:
                continue
            assert size==1 and sources<=H and not H&set('ab')
            assert len(H&set('ye'))==1
            forced+=1
    # Number of rows used at x, at z through B, then at a.
    assert 2+1+1==4
    tx=4//2
    tz=tx//2+(1+1)//2
    ta=1+(1+1)//2
    assert (tz//2+ta//2)//2==1
    assert forced==2
    return tested,forced

if __name__=='__main__':
    print(audit())
