"""OpenAI Codex. Two-cover and parity audit for a single universal tip."""
from collections import Counter
from itertools import combinations

def audit():
    ans=Counter()
    for n in range(12,25,2):
        k=n-1
        for g in range(1,n):
            both=g+1
            singles=n-g-2-both
            if singles<0:continue
            assert singles%2==1
            for left in range(singles+1):
                holes={(int(i>=left),2+i) for i in range(singles)}
                holes.update((u,i) for u in range(2) for i in range(2+singles,n-g))
                p=[0,0]+[sum(i in e for e in holes) for i in range(2,n)]
                assert sum(p)==len(holes)==k and max(p)==2
                for a,b in combinations(range(2,n),2):
                    if not (p[a] or p[b]):
                        if g>=3:
                            t=[sum(u in e for e in holes) for u in range(2)]
                            assert min(t)>=4 and max(t)<=k-4
                            assert p.count(1)+2>=3
                            ans['temporary']+=1
                        continue
                    v=a if p[a] else b
                    for u in range(2):
                        if (u,v) not in holes:continue
                        new=holes-{(u,v)}|{(a,b)}
                        t=[sum(i in e for e in new) for i in range(n)]
                        assert all(i<=j for i,j in zip(p,t))
                        assert sum(t)==2*k
                        ans['replace']+=1
                        # For a present pair the two missing stars are disjoint.
                        for i,j in combinations(range(n),2):
                            if (i,j) in new or t[i]+t[j]!=k:continue
                            assert 0<p[i]+p[j]<k
                            ans['new cover']+=1
    return ans

if __name__=='__main__':
    assert __debug__
    print(audit())
