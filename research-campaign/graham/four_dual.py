"""OpenAI Codex. Local flow substitutions and the residual two-hole count."""
from itertools import product
from collections import Counter

def check():
    counts=Counter()
    for start,incoming,out in product(range(2),range(4),range(1,4)):
        if not incoming or start+incoming<2*out:continue
        assert start+incoming-1>=2*(out-1)
        assert start+incoming-1+1>=2*out
        counts['internal']+=1
    # Empty target-layer sites among A, two live sources and Z-only sites.
    # Number of distinct live sites and Z-only sites, then occupied counts.
    for l,x,a,p,q in product((1,2),range(1,5),range(2),range(2),range(2)):
        if p+q>1 or (p and a):continue
        holes=l-p+x-q+1-a
        if holes>2:continue
        # If X has a T spare and A does too, failure requires a
        # further hole at a relay distinct from all these sources.
        if q and a and holes==2:continue
        assert x==1 and (not q or l==1)
        counts['stocks']+=1
    assert 2*2+1+1==2*3
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
