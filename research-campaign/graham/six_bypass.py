"""OpenAI Codex. Check pair capacities and occupied relay conflicts."""
from itertools import product

def check():
    count=0
    for h,y,z in product(range(4),repeat=3):
        if h and y==h:
            continue
        # Ordered indices on the bypass. Zero denotes absence.
        # Resources are triples of (first group,second group,shared).
        if not h:
            prefix=(0,0,1)
            end=(1,3,0)
        elif z<h:
            prefix=(1,0,0)
            end=(0,3,1)
        elif y<z:
            prefix=(0,1,0)
            end=(1,2,1)
        else:
            assert h<y
            prefix=(1,0,0)
            end=(0,3,1)
        assert tuple(sum(row) for row in zip(prefix,end,(2,0,0)))==(3,3,1)
        count+=1
    tests=0
    for p in product(range(6),repeat=6):
        if any(p[i]==p[i+1] for i in (0,2,4)):
            continue
        assert any(p[i]!=p[j+1] for i in (0,2,4) for j in (0,2,4) if i!=j)
        tests+=1
    return count,tests

if __name__=='__main__':
    assert __debug__
    print(check())
