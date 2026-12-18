"""OpenAI Codex. Check the reassignment when an occupied path consumes a gateway."""
from itertools import combinations,combinations_with_replacement,product

def test(n):
    count=0
    for rows in combinations_with_replacement(list(combinations(range(n),2)),n+2):
        for last in set().union(*rows):
            assert any(sum(g in other for j,other in enumerate(rows) if j!=i)>=3
                       for i,row in enumerate(rows) if last in row for g in range(n) if g!=last)
            count+=1
    return count

def pairs():
    count=0
    for labels in product((1,2,3),repeat=2):
        E=[(g,i) for g,t in enumerate(labels) for i in range(2) if t>>i&1]
        if len({i for g,i in E})==2:
            assert any(g!=h and i!=j for (g,i),(h,j) in product(E,repeat=2))
            count+=1
    return count

if __name__=='__main__':
    print(test(2),test(3),pairs())
