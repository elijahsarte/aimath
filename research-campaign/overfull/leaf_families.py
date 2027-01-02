"""OpenAI Codex. Check the saturated fan, low centers and the split."""
from collections import Counter
from itertools import product

def audit():
    stats=Counter()
    for k in range(19,102,2):
        for t in range(3,k+1):
            for s in range(1,min(t,k-t)+1):
                outside=k-t-s
                # Relax to F=k and largest possible overlap b.
                for j in range(max(0,outside-1),2*outside//(t-1)+1):
                    cost=t*j-min(t,j)+2
                    if j==0:
                        assert outside<t-1
                        stats['outside']+=1
                    else:
                        assert cost>2*outside
                        stats['inside']+=1
        for leaves in (2,3,4):
            for F in range(k-1,k+1):
                excess=2*F-2*(k+1)+leaves
                if excess<0:continue
                assert F-3*excess-leaves-2>=5
                stats['reserve']+=1
        for r in range(2,k):
            h=k+1-r
            total=k*(k+3-2*r)+r*(r-1)
            assert total%2==0 and h+2-2*(total//(2*k))<=r
            assert k*(h+2)-total==h*r
            for l,t,paid in product(range(1,h+1),(1,2),(False,True)):
                if r==2 and t==2 and not paid:continue
                assert r+l-1>l-1+t-int(paid)
                stats['low']+=1
            stats['split']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
