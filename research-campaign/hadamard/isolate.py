"""Dual isolate image for the 27-edge profile."""
from itertools import combinations_with_replacement as comb
from collections import Counter
def profiles27():
    for t in comb((0,2,4),9):
        if sum(t)!=12:continue
        for o in comb((1,3,5,7,9),14):
            if sum(o)!=42:continue
            e=(sum(i*i for i in t+o)-150)//8
            if e not in (0,1,2,3,4,5,6):continue
            def rec(j,l,L):
                if j==14:
                    if l==0:yield tuple(L)
                    return
                b=o[j]
                for k in range(L[-1] if j and o[j-1]==b else 0,min(b,l)+1):
                    if abs(b+2*k-6)<=3:yield from rec(j+1,l-k,L+[k])
            for L in rec(0,12,[]):
                S=tuple(b-1 for b in t)+tuple(b+2*k-6 for b,k in zip(o,L))
                if sum(i*i for i in S)!=63:continue
                if sum(i*j for i,j in zip(S[9:],L))!=0:continue
                if sum(i*j for i,j in zip(S,t+o))!=-42:continue
                yield e,t,tuple(zip(o,L)),S
if __name__=="__main__":
    ans=list(profiles27())
    print(Counter(e for e,*_ in ans))
    for z in ans[:10]:print(z)
    assert len(ans)==2
    for e,t,o,S in ans:
        # At least two even neighbors of a degree-three vertex.
        assert e==0 and set(t)=={0,2} and all(b==3 for b,k in o)
        assert max(k for b,k in o)>=2
