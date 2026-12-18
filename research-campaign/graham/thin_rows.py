"""OpenAI Codex. Last-gateway and two-row selection, without graph assumptions."""
from itertools import combinations,combinations_with_replacement,product

def audit(n):
    checked=rigid=0
    sets=[frozenset(s) for k in range(2,n+1) for s in combinations(range(n),k)]
    for a,b in combinations_with_replacement(sets,2):
        for g in range(n):
            possible=any(i!=j for i,j in product(a-{g},b-{g}))
            assert possible!=(a==b and len(a)==2 and g in a)
            checked+=1
            rigid+=not possible
    return checked,rigid

if __name__=='__main__':
    print([audit(n) for n in range(2,6)])
