"""OpenAI Codex. Audit exceptional pairs and the ordering inequality."""
from itertools import combinations_with_replacement
from collections import Counter

def audit():
    stats=Counter()
    for n in range(12,33,2):
        k=n-1
        for t in range(3,n-2):
            for u in range(1,t+1):
                for j in range(n-2):
                    if t+u+j<k:continue
                    # Largest possible overlap of earlier omissions at the center.
                    b=min(j,t)
                    if 2*(t+u)+j*t>2*k+b:continue
                    assert j==0 and t+u==k
                    stats['bound']+=1
        for r in range(2,n):
            h=n-r
            twice=k*(n+2-2*r)+r*(r-1)
            assert twice%2==0 and h+2-2*(twice//(2*k))<=r
            assert k*(h+2)-twice==r*h
            assert k*r-r*h==r*(r-1)
            stats['split']+=1
            # A pair cover has r+1 common missing neighbors since F=k.
            both=r+1
            singles=n-2-r-both
            if singles<0:continue
            for a in range(singles//2+1):
                u=both+a
                t=both+singles-a
                assert u+t==k and 2<=u<=t<=h-1
                for p in combinations_with_replacement(range(3),both):
                    for b in range(singles+1):
                        X=list(p)+[1]*b+[0]*(singles-b)
                        Y=[d-x for d,x in zip([2]*both+[1]*singles,X,strict=True)]
                        if not min(sum(X),sum(Y)):continue
                        i=next(i for i,x in enumerate(X) if x and sum(Y)>Y[i])
                        j=next(j for j,y in enumerate(Y) if y and j!=i)
                        assert i!=j and X[i] and Y[j] and sum(X)+sum(Y)==k
                        stats['reserve']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
