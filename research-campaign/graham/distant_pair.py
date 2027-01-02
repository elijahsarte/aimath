"""OpenAI Codex. Count disjoint blocking sites and check transmission costs."""
from itertools import product

def verify():
    rows=0
    for offers in product(((0,0),(0,1),(1,0)),repeat=8):
        holes=[]
        for i,(gateway,exit_spare) in enumerate(offers):
            holes.append(2*i+int(bool(gateway)))
            assert not (exit_spare if gateway else gateway)
        assert len(set(holes))==8
        h=1+2+sum(2-g-e for g,e in offers)
        for s,L in product(range(2),range(1,6)):
            units=[1]*s+[2]*(3-s)+[L+2]
            assert sum(units)==8+L-s<=h+2
            rows+=1
    return rows

if __name__=='__main__':
    assert __debug__
    print(verify())
