"""Exhaustive ordinary and ceiling-mass tests at the distinguished root."""
from itertools import combinations_with_replacement
from functools import lru_cache

def test(cols,goal):
    edges = [(i,j) for i in range(10) for j in range(i)
             if i//5 == j//5 or (i<9 and j and cols[i-5] & (1<<(j-1)))]
    moves = edges + [(j,i) for i,j in edges]
    @lru_cache(maxsize=50000)
    def solve(c):
        if c[0]+sum(x//2 for x in c[1:5]) >= goal:
            return True
        for i,j in moves:
            if i and c[i]>=2:
                d=list(c)
                d[i]-=2
                d[j]+=1
                if solve(tuple(d)):
                    return True
        return False
    total=0
    for piles in combinations_with_replacement(range(10),9+goal):
        c=[0]*10
        for x in piles:
            c[x]+=1
        if goal==2:
            c=[max(0,2*x-1) for x in c]
        assert solve(tuple(c)),(cols,goal,c)
        total+=1
    print(cols,goal,total,flush=True)

for cols in [(3,5,10,12),(3,3,12,12)]:
    for goal in (1,2):
        test(cols,goal)
