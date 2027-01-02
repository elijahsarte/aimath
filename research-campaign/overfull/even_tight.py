"""OpenAI Codex. Check fan inequalities and two-special-vertex splitting."""
from collections import Counter
from itertools import product,combinations_with_replacement
from math import comb

def audit(top=60):
    stats=Counter()
    for n in range(22,top+1,2):
        for F in range(n//2+1):
            c=n//2+F
            assert 1+F<=c<=n and c+n//2-F==n
            for g in range(max(0,n-2*F),n+1):
                E=2*F-n+g
                assert 0<=E<=g
                if g<3:
                    assert n-g-3*E>=14
                    stats['matching']+=1
                else:
                    assert E+2<2*g
                    stats['isolated']+=1
        for r in range(3,n+1):
            h=n-r
            e=n*(n+2)//2-n*r+comb(r,2)
            assert h+2-2*(e//n)<=r and (h+2-r)%2==0
            assert n*(h+2)-2*e==n*r-2*comb(r,2)
            for s in range(1,r+1):
                for match in range(1+(r<=h)):
                    for p in range(2+match):
                        ordinary=(h-match)*s
                        x=p*s
                        y=(1+match-p)*s
                        assert ordinary+x+y+(r-s)*s+2*comb(s,2)==n*s
                        assert (h-match)+p+(1+match-p)+(r-s)+(s-1)==n
                        assert comb(s,2)-(s-1)==comb(s-1,2)
                        stats['splits']+=1
    for t,u in combinations_with_replacement(range(4),2):
        if max(0,t-1)+max(0,u-1)>2:continue
        for a,b in product(range(1+(t==1)),range(1+(u==1))):
            assert min(t+b,u+a)<3
            stats['fan']+=1
    for ports in product(range(3),repeat=7):
        assert max(Counter(ports).values())>=3
        stats['ports']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
