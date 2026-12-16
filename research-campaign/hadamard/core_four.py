"""OpenAI Codex. Refine small classes to singletons before column tests."""
from cut_four import passed,images,moments,Counter
from itertools import combinations,product
from itertools import permutations


def refinements(K,L):
    g=max(range(len(K)),key=lambda i:K[i][0])
    small=[i for i in range(len(K)) if i!=g for _ in range(K[i][0])]
    t=len(small)
    assert t<=12
    pk=[(1,*K[i][1:]) for i in small]+[K[g]]
    potential={}
    for i,j in combinations(range(t),2):
        potential.setdefault((small[i],small[j]),[]).append((i,j))
    lists=[]
    for (i,j),pairs in potential.items():
        lists.append(tuple(combinations(pairs,L[i][j]//(1+(i==j)))))
    blocks=[[i for i,x in enumerate(small) if j==x] for j in range(len(K))]
    perms=[sum(v,())+(t,) for v in product(*(permutations(B) for B in blocks))]
    seen=set()
    for chosen in product(*lists):
        M=[[0]*(t+1) for _ in range(t+1)]
        for edges in chosen:
            for i,j in edges:
                M[i][j]=M[j][i]=1
        for i,j in enumerate(small):
            M[i][-1]=M[-1][i]=K[j][-1]-sum(M[i])
        if min(M[-1])<0:continue
        M[-1][-1]=L[g][g]
        assert sum(M[-1])==K[g][0]*K[g][-1]
        key=min(tuple(M[i][j] for i in p for j in p) for p in perms)
        if key in seen:continue
        seen.add(key)
        yield pk,M
