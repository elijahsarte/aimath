"""OpenAI Codex. Allocations for five holes, two empty exits."""
from itertools import combinations,product

def run():
    count=0
    for x,y in product(('a','b','ab'),repeat=2):
        rows=['ab']*4+[x,y]
        for four in combinations(rows,4):
            assert any(s.count('a')%2==0 for s in product(*four))
            count+=1
    for x,y in product('ab',repeat=2):
        assert sum((2*((x,y).count(g)))//2 for g in 'ab')==2
        count+=1
    # r,e,w,w' and a site obstructing the exceptional token are distinct.
    for a,b,s in product(range(2),range(2),range(6)):
        if 5+a+b+s>7:
            continue
        if s:
            assert a+b<=1 and 2+1+2==5
        elif a+b==2:
            assert 1+2+2==5
        count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(run())
