"""OpenAI Codex. Audit detachment budgets at zero gap over all small counts."""
from collections import Counter
from itertools import product
from math import comb

def audit(top=51):
    stats=Counter()
    for n in range(3,top+1,2):
        for r in range(1,n):
            h=n-r
            for f in range(min(r,comb(h,2))+1):
                total=n+comb(h,2)-f
                need=(h+1-r)//2
                assert 2*(total-n*need)==r*(r+1)-2*f>=0
                assert h+1-2*(total//n)<=r
                for D in range(r+1):
                    delta=2*f+D-r
                    if delta<0:continue
                    used=r*h-D
                    assert n*(h+1)-2*total-used==delta
                    assert n*r-used-r*(r-1)==r+D>=delta
                    stats['budgets']+=1
    # For all very small loads, recheck the parity and loop allocation.
    for n in (3,5,7):
        for r in range(1,n):
            h=n-r
            for loads in product(range(min(h,r)+1),repeat=n):
                D=h*r-sum(loads)
                if not 0<=D<=r:continue
                odd=sum((r-v)%2 for v in loads)
                if odd>r+D:continue
                assert sum((r-v)//2 for v in loads)>=comb(r,2)
                stats['loads']+=1
    print(stats)
    return stats

if __name__=='__main__':
    assert __debug__
    audit()
