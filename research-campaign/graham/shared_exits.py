"""OpenAI Codex. Varying exit sets, including three gateways with three exits each."""
from itertools import combinations_with_replacement,combinations

def check():
    counts=[0]*7
    for L in range(1,7):
        for g in range(L):
            h=L-g
            for b in range(h):
                H=h-1-b
                for j in range(b+1):
                    u=b-j
                    F=L+1-j
                    assert F-H==g+2+u
                    if L==1:
                        assert j==0 and H==0 and g==0
                    if L==2:
                        assert b<=1 and 2-g>H
                    if L==3 and b==2:
                        assert H==g==0
                    if L in (4,5):
                        assert F-H>=2
                        if u==4:
                            assert (L,g,H,j)==(5,0,0,0)
                    for d in range(2,8):
                        k=max(1,2-g,6-g-d)
                        if L<=5 and k<=H:
                            assert d>b
                        if d<=u and L<=5:
                            assert k-H>=7-L+j
                        counts[L]+=1
    return counts[1:]

def intersections():
    tested=0
    for u in (2,3,4):
        sets=[x for x in range(1<<u) if x.bit_count()>=2]
        for a,b in combinations_with_replacement(sets,2):
            if u<=3 or max(a.bit_count(),b.bit_count())>=3:
                assert a&b
            tested+=1
        for triple in combinations_with_replacement(sets,3):
            assert any(x&y for x,y in combinations(triple,2))
            tested+=1
    return tested

def family(m):
    # Two cliques joined by a cyclic cubic bipartite graph, plus two tips.
    exits=list(range(m))
    gateways=list(range(m,2*m))
    r,x=2*m,2*m+1
    N=[set() for _ in range(x+1)]
    for a,b in list(combinations(exits,2))+list(combinations(gateways,2))+[(r,y) for y in exits]+[
            (y,gateways[(y+i)%m]) for y in exits for i in range(3)]+[(x,z) for z in gateways]:
        N[a].add(b)
        N[b].add(a)
    assert not set.intersection(*(N[y]&N[r] for y in N[x]))
    for a in range(len(N)):
        for b in range(len(N)):
            if a==b or a in N[b] or N[a]&N[b]:
                continue
            assert sum(len(N[y]&N[b])>=3 for y in N[a])>=3
    return len(N)

if __name__=='__main__':
    print(check(),intersections(),[family(m) for m in range(6,13)])
