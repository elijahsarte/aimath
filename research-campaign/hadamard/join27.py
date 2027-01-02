"""OpenAI Codex. Intersect the dual tables and positive isolate screens."""
from dual_pair27 import good, Counter
from isolate27 import sources,refine,graphic,isolates,cliques


def joined(C):
    for K,L,ws in sources():
        for g in refine(K,L):
            if not graphic(K,g):continue
            candidates=[w for w in ws if good(K,g,w)]
            if not candidates:continue
            C['paired']+=1
            a,opts=isolates(K,g,'match')
            if not opts:continue
            C['one']+=1
            survivors=[w for w in candidates if cliques(a,opts,w.count((0,-1)))]
            if survivors:
                C['multi']+=1
                yield K,g,survivors


if __name__=='__main__':
    C=Counter()
    D=Counter()
    for K,g,ws in joined(C):
        for w in ws:D[tuple(w.count((d,d%2-1))for d in range(6))]+=1
    print(C,D)
    assert C==dict(paired=10316,one=2003,multi=432)
    assert D=={(2,2,7,11,0,1):293,(3,1,6,12,0,1):139,
               (3,1,5,13,1,0):91,(4,0,4,14,1,0):8}
