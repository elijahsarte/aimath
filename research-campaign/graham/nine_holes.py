"""OpenAI Codex. Nine-hole budget and two-delivery assignment audit."""
from itertools import product

def budgets():
    profiles=[]
    for H,E,N,z,b in product(range(4),range(2,9),range(7),range(1,5),range(1,5)):
        if E<H+2+z+b or 1+E+H+N+z+b>9:
            continue
        assert E+N<=6 and z+b<=3
        assert H==0 or N<=2
        if z==1:
            assert 2*(E+N)>E+N+2*N+2*E-4-2*(z+b)
        else:
            assert (H,E,N,z,b)==(0,5,0,2,1)
        profiles.append((H,E,N,z,b))
    return len(profiles)

def pairing():
    # Each of two donors can reach each gateway through distinct neighbors.
    # Enumerate all equality relations on these four intermediate choices.
    possible=set()
    for seq in product(range(4),repeat=4):
        a,b,c,d=seq
        if a==b or c==d:
            continue
        rel=tuple(seq.index(x) for x in seq)
        possible.add(rel)
    outcomes=[]
    for a,b,c,d in possible:
        choices={(i,j) for i,u in enumerate((a,b)) for j,v in enumerate((c,d)) if u!=v}
        assert choices
        outcomes.append({i+j for i,j in choices})
    cases=0
    for opt in product(outcomes,repeat=5):
        b=sum(min(row) for row in opt)
        assert b//2+(10-b)//2>=4
        cases+=1
    return len(possible),cases

def redirect():
    checks=0
    for piles in ((4,0),(2,2)):
        for src in range(2):
            if not piles[src]:
                continue
            assert sum((p-int(i==src))//2 for i,p in enumerate(piles))>=1
            checks+=1
    return checks

if __name__=='__main__':
    assert __debug__
    print(budgets(),pairing(),redirect())
