"""OpenAI Codex. Classify four far pairs when three holes remain."""
from itertools import product,combinations_with_replacement,combinations
from collections import Counter

def classify(rows,t):
    n=len(t)
    if n==2:
        return 'common'
    if any(len(set(a))==4 for a in product(*rows)):
        return 'matching'
    for triple in combinations(rows,3):
        if len(set().union(*triple))==2:
            return 'triple'
    assert n==3
    for g in range(n):
        assert sum(g in row for row in rows)>=2
    for e in (1,2):
        sites={i for i,v in enumerate(t) if v&e}
        if len(sites)>=2:
            for trio in combinations(rows,3):
                assert any(a!=b for i,j in combinations(trio,2) for a in i&sites for b in j&sites)
            return 'three'
    raise AssertionError

def run(n):
    result=Counter()
    for t in product((1,2,3),repeat=n):
        options=[set(s) for k in range(2,n+1) for s in combinations(range(n),k)
                 if all(any(t[v]&e for v in s) for e in (1,2))]
        for rows in combinations_with_replacement(options,4):
            if len(set().union(*rows))==n:
                result[classify(rows,t)]+=1
    return result

if __name__=='__main__':
    for n in range(2,6):
        print(n,run(n),flush=True)
