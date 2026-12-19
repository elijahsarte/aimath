"""OpenAI Codex. Check budgets and the exceptional fan configuration."""
from collections import Counter
from itertools import combinations,product
from math import comb

def audit(top=44):
    stats=Counter()
    for n in range(22,top+1,2):
        m=n//2
        for z in range(m+1,n):
            for W in range(z//2+1):
                r=z-W
                h=n-r
                for D in range(z-2*W+1):
                    for M in range(min(z-m-1,(z-2*W-D)//2)+1):
                        F=z-M
                        if r>=m:
                            K=h-D
                            assert r-D>=K and h-1<=r
                            assert 2*F-r-D>=K and r*r+D-(n-K)==2*comb(r,2)
                            stats['exchange']+=1
                        else:
                            assert W>F-m>=1 and D<r
                            assert F+D<=2*r
                            if F+D==2*r:
                                assert M==0 and 2*W+D==z
                                assert (W,D)!=(2,0)
                                stats['equality']+=1
                            stats['temporary']+=1
                for s in range(1,r+1):
                    for d in range(s+1):
                        for omit in (0,1):
                            if not 0<=d-omit<s:continue
                            special=n-(h-omit)-(r-s)-(s-1)
                            assert special==1+omit
                            assert s+d-special==(s-1)+(d-omit)
                            assert h*s-d-(h-omit)==h*(s-1)-(d-omit)
                            stats['splits']+=1
    # Every repeated zero has two senders in the extremal equality case.
    # Test covers by two tips, including either or both repeated zeros.
    senders=range(4)
    for W in (2,3,4):
        for marks in product(list(combinations(senders,2)),repeat=W):
            for D in range(0 if W>2 else 1,4):
                pairs=[{v,4+j} for j,row in enumerate(marks) for v in row]
                pairs.extend({j,4+W+j} for j in range(D))
                covers=[e for e in combinations(range(4+W),2) if all(set(e)&f for f in pairs)]
                assert len(covers)<=1 and all(e==marks[0] for e in covers)
                stats['covers']+=1
                stats['unique']+=len(covers)
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
