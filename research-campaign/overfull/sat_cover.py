"""Exhaustively test maximum saturated coverage on simple tips through six."""
from itertools import combinations
def check(n):
    edges=list(combinations(range(n),2))
    checked=0
    for mask in range(1<<len(edges)):
        adj=[0]*n
        for i,(u,v) in enumerate(edges):
            if mask>>i&1:
                adj[u]|=1<<v
                adj[v]|=1<<u
        # For each vertex set U, possible to cover exactly U?
        ok=[False]*(1<<n)
        ok[0]=True
        for U in range(1,1<<n):
            i=(U&-U).bit_length()-1
            nbr=adj[i]&U
            while nbr:
                j=nbr&-nbr
                if ok[U^(1<<i)^j]:
                    ok[U]=True
                    break
                nbr-=j
        for i in range(n):
            for U in range(1<<n):
                ok[U] |= ok[U|(1<<i)]
        # Relabel any prescribed s vertices to the first s.
        for s in range(1,n+1):
            if ok[(1<<s)-1]: continue
            assert min(x.bit_count() for x in adj[:s])<=s-1
            checked+=1
    return checked
print(sum(check(n) for n in range(1,7)),'uncoverable sets checked up to relabeling')
for q in range(3,101):
    for s in range(2,101):
        assert (s-1)*(q+1)>s+1
