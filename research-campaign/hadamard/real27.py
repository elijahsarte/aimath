"""OpenAI Codex. Intersect pairwise graph existence with dual walk signatures."""
from pair_masks27 import supported, feasible
from join27 import joined,isolates,Counter


def real(C):
    for K,g,ws in joined(C):
        a,opts=isolates(K,g,'match')
        candidates=[]
        for s in sorted({w.count((0,-1))for w in ws}):
            if not supported(g,a,opts,s):break
            candidates.extend(w for w in ws if w.count((0,-1))==s)
        if candidates:
            C['real']+=1
            yield K,g,candidates


if __name__=='__main__':
    C=Counter()
    D=Counter()
    for K,g,ws in real(C):
        for w in ws:D[tuple(w.count((d,d%2-1))for d in range(6))]+=1
    print(C,D)
    print(feasible.cache_info())
    assert C==dict(paired=10316,one=2003,multi=432,real=183)
    assert D=={(3,1,6,12,0,1):96,(2,2,7,11,0,1):87,(3,1,5,13,1,0):36}
