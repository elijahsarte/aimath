"""OpenAI Codex. Audit all two-center structures up to 24 tips."""
from itertools import combinations
from collections import Counter

def check():
    stats=Counter()
    for n in range(12,25,2):
        k=n-1
        for r in range(2,n-1):
            both=r+1
            singles=n-2-r-both
            if singles<0:continue
            for left in range(singles+1):
                # 0 and 1 cover all omissions. Single incidences go first.
                holes={(int(i>=left),i+2) for i in range(singles)}
                holes.update((u,j) for u in (0,1) for j in range(2+singles,n-r))
                t=[sum(i in pair for pair in holes) for i in range(n)]
                assert sum(t)==2*k and t[0]+t[1]==k and min(t[:2])>=3
                assert all(d<=2 for d in t[2:])
                for a,b in combinations(range(2,n),2):
                    if (a,b) in holes:continue
                    if t[a] or t[b]:
                        v=a if t[a] else b
                        pair=min(e for e in holes if v in e)
                        new=(holes-{pair})|{(a,b)}
                        assert len(new)==k
                        assert all(d<=sum(i in e for e in new) for i,d in enumerate(t) if i>=2)
                        assert not any(all(i in e or j in e for e in new)
                                       for i,j in combinations(range(n),2))
                        stats['replace']+=1
                    elif r>=4:
                        # a,b are not among the original universal tips.
                        p=[0,0]+t[2:]
                        y=[t[0]-1,t[1]]+[int(i==b) for i in range(2,n)]
                        assert sum(p)==sum(y)==k
                        assert max(p)<=2 and max(y)<=k-5
                        assert any(i!=b and p[i] for i in range(2,n))
                        for i in range(n):
                            deg=k-t[i]-int(i in (a,b))+int(i in (0,a))
                            assert deg+p[i]+y[i]==k
                        assert min(t[:2])>=5 and k-3>max(t[:2])
                        stats['temporary']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(check())
