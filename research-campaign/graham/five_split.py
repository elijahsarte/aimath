"""OpenAI Codex. Enumerate all relay coincidences for two packed donors."""
from itertools import product

def check():
    cases=collisions=0
    # Normalize the first donor's two distinct relay names to 0 and 1.
    for x,y in product('CZ',repeat=2):
        for i,j in product(range(4),repeat=2):
            if i==j or (i,j)==(3,2) or (3 in (i,j) and 2 not in (i,j)):
                continue
            # Each relay can forward to any gateway indicated at that site.
            edges=[(0,'B'),(1,x),(i,'B'),(j,y)]
            ways=[(a,b) for a in (0,1) for b in (i,j) if a!=b
                  and any((a,'B') in edges and (b,t) in edges or
                          (b,'B') in edges and (a,t) in edges for t in 'CZ')]
            assert ways
            for t in {x,y}:
                assert any(a!=b and (((a,'B') in edges and (b,t) in edges)
                           or ((b,'B') in edges and (a,t) in edges))
                           for a in (0,1) for b in (i,j))
            cases+=1
            collisions+=int(i==1 and j==0)
    print(cases,collisions)

if __name__=='__main__':
    assert __debug__
    check()
