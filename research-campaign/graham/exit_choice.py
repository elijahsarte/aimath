"""OpenAI Codex. Exact tests of the unprotected gateway alternatives."""
from itertools import combinations_with_replacement,combinations,product
from collections import Counter

def works(rows,hole,e):
    for sel in product(*rows):
        if sum(((sel.count(i)+int(i!=hole))//2+int(i==e))//2 for i in range(3))>=2:
            return True
    return False

def audit():
    for sizes in [(5,0,0),(4,1,0),(3,2,0),(3,1,1),(2,2,1)]:
        rows=sum(((x,)*n for x,n in zip(((0,1),(0,2),(1,2)),sizes)),())
        assert any(all(works(rows[:i]+rows[i+1:],-1,e) for e in range(3)) for i in range(5)) == (sizes!=(5,0,0))
        print(sizes)
        for i,r in enumerate(rows):
            if i and r==rows[i-1]:
                continue
            a=rows[:i]+rows[i+1:]
            print(r,[[e for e in range(3) if not works(a,h,e)] for h in (-1,0,1,2)])

if __name__=='__main__':
    audit()
