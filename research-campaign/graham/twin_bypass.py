"""OpenAI Codex. Check allocations after two disjoint bypasses."""
from itertools import combinations_with_replacement,product

def solve(stock,pairs,ends):
    for n in range(pairs+1):
        totals=[(stock[i]+a)//2+ends.count(i) for i,a in enumerate((n,pairs-n))]
        if sum(t//2 for t in totals)+ends.count(2)>=2:
            return True
    return False

def verify():
    counts=[]
    for occupied in (0,1,2):
        stock=(1,)*occupied+(0,)*(2-occupied)
        pairs=6-occupied
        fails=[]
        for ends in combinations_with_replacement(range(3),2):
            if not solve(stock,pairs-2,ends):
                fails.append(ends)
        counts.append(fails)
    assert counts==[[],[],[(0,0),(1,1)]]
    for j in range(3):
        assert 6-j-1>2*(2-j)
    return counts

if __name__=='__main__':
    print(verify())
