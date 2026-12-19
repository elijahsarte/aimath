"""OpenAI Codex. Construct and verify the entire completed coloring."""
from itertools import permutations
from collections import Counter

def check(perm):
    d=len(perm)
    k=3*d
    x,y,w=k,k+1,k+2
    assert sorted(perm)==list(range(d)) and d%2==1
    groups=[list(range(i*d,(i+1)*d)) for i in range(3)]
    edge=lambda i,j:tuple(sorted((i,j)))
    wanted=Counter((i,j) for j in range(k) for i in range(j))
    for i in range(d):
        for a,b in [(i,d+i),(d+i,2*d+i),(2*d+i,perm[i])]:
            del wanted[edge(a,b)]
    for i in range(k):
        wanted[i,x]=2-i//d
        wanted[i,y]=i//d
        wanted[i,w]=1
    got=Counter()
    for p,special in enumerate(((x,y,w),(x,w,y),(w,x,y))):
        A,B,C=groups[p],groups[(p+1)%3],groups[(p+2)%3]
        if p==2:B=list(perm)
        for c in range(d):
            pairs=[]
            for i in range(d):
                j=(c-i)%d
                if i!=j:pairs.append((A[i],B[j]))
                if i<j:pairs.append((C[i],C[j]))
                if i==j:
                    pairs.extend((a,special[a//d]) for a in (A[i],B[i],C[i]))
            assert sorted(v for e in pairs for v in e)==list(range(k+3))
            got.update(edge(a,b) for a,b in pairs)
    assert got==wanted
    return sum(got.values())

if __name__=='__main__':
    assert __debug__
    for d in (1,3,5,7):
        print(d,sum(check(p) for p in permutations(range(d))),flush=True)
