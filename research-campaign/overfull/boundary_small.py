"""OpenAI Codex. Interfaces of two seven-vertex shores with two or three ports."""
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from seven_ports import graphs
from repeat_test import paint

def classify(g,c):
    deg=[sum(v in e for e in g) for v in range(7)]
    if len(g)>14 or max(deg)>5:return
    def gap(s):
        return 5*(len(s)//2)-sum(i in s and j in s for i,j in g)
    tight=[set(s) for n in (1,5) for s in combinations(range(7),n) if gap(s)==0]
    cuts=[(set(s),gap(s)) for n in (2,4,6) for s in combinations(range(7),n) if gap(s)<c]
    groups=[a for n in (2,3) for a in combinations(range(c),n)]
    pool=[i for i in range(7) if deg[i]<5]
    for ports in combinations_with_replacement(pool,c):
        if any(deg[i]+ports.count(i)>5 for i in ports):continue
        def mask(s):
            return sum(1<<k for k,i in enumerate(ports) if i in s)
        bad=tuple(sorted({mask(s) for s,h in cuts if mask(s).bit_count()>h}))
        avoid=tuple(sorted({mask(s) for s in tight}))
        collisions=0
        success=0
        for k,group in enumerate(groups):
            if len({ports[j] for j in group})!=len(group):
                if len(group)==2:collisions|=1<<k
                continue
            if paint(g,ports,*group):success|=1<<k
        yield (collisions,success,bad,avoid)

def check(c,reps):
    groups=[a for n in (2,3) for a in combinations(range(c),n)]
    labels=[sum(1<<i for i in a) for a in groups]
    pool=Counter(sig for g in reps for sig in classify(g,c))
    total=sum(pool.values())
    weak=sum(v for k,v in pool.items() if k[2])
    print('ports',c,total,weak,len(pool),flush=True)
    def rename(m,p):
        return sum(1<<p[j] for j in range(len(p)) if m>>j&1)
    # Only permute the side with a violation.
    tested=0
    for col,ok,bad,avoid in pool:
        if not bad:continue
        left=set()
        for perm in permutations(range(c)):
            idx=[labels.index(rename(m,perm)) for m in labels]
            left.add((rename(col,idx),rename(ok,idx),
                      tuple(sorted(rename(m,perm) for m in bad)),
                      tuple(sorted(rename(m,perm) for m in avoid))))
        for x,y,v,w in left:
            for u,z,a,b in pool:
                tested+=1
                if x&u or y&z:continue
                if any(not i&~j for i in v for j in b):continue
                if any(not i&~j for i in a for j in w):continue
                raise AssertionError((c,x,y,v,w,u,z,a,b))
    print('comparisons',tested,flush=True)
    return total,weak,len(pool),tested

if __name__=='__main__':
    assert __debug__
    reps=list(graphs())
    for c in (2,3):
        assert check(c,reps)[:2]=={2:(19406,1),3:(49097,11)}[c]
