"""OpenAI Codex. Exact two-axis exceptional-coordinate incidence."""
from itertools import product,combinations,permutations,combinations_with_replacement
from collections import Counter
from functools import lru_cache
from check_even import inputs,contents,json,options

s=(-1,-1,-1,1,1)
pairs=tuple(combinations(range(5),2))
def signs(x):
    return tuple(1-2*(x>>i&1) for i in range(5))

def exceptional(r):
    return tuple(sorted((u-1,d) for d,u in r if u!=1))

def test():
    data=list(inputs(30))
    for i in [9,14,15,18,19]:
        r,K,b,vs=data[i]
        Ls=[L for j,L,g in json.loads(contents(30)) if j==i]
        print(i,exceptional(r))
        lows=[j for j,k in enumerate(K) if k[3]!=1]
        T=Counter(tuple(L[j][k] for j in lows for k in lows) for L in Ls)
        print(len(T),T.most_common(3))
        for L in Ls[:2]:
            print('dual',set(exceptional(w) for w in options(r,K,vs,L,30)))

if __name__=='__main__':test()
