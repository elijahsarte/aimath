"""Construct all complete exteriors for k=t+1, up to vertex permutation."""
from itertools import combinations
from collections import Counter
from detach import split


def construct(t,s,b):
    k = t+1
    r = t-s
    c = 2*s+b
    assert b<=r and c<=k and (t%2 or c<=t) and (s<2 or k>=5)
    apex = k
    edges = [(apex,v,2*v+i) for v in range(s) for i in range(2)]
    for u,v in combinations(range(s),2):
        if s==2:
            color = 4
        elif u==0:
            color = 2*(1+v%(s-1))+1
        else:
            color = 2*((u+v)%s)
        edges.append((u,v,color))
    # split expects the apex labeled zero and the ordinary groups positive
    stubs = {v+1:set(range(k))-{a for i,j,a in edges if v in (i,j)} for v in range(s)}
    stubs[0] = set(range(2*s,c))
    loads = Counter(x for group in stubs.values() for x in group)
    spare = [r-loads[x] for x in range(k)]
    assert min(spare)>=0
    assert sum(x%2 for x in spare)==(k-c if t%2 else c)
    left = r*(r-1)//2
    loops = Counter()
    for x,n in enumerate(spare):
        use = min(n//2,left)
        if use:
            loops[x] = use
            left -= use
    assert left==0
    for (u,v),a in split(k,r,stubs,loops).items():
        edges.append((apex if u==0 else u-1 if u>0 else u,v,a))
    seen = set()
    counts = Counter()
    for u,v,a in edges:
        assert u!=v and 0<=a<k
        for w in (u,v):
            assert (w,a) not in seen
            seen.add((w,a))
        counts[tuple(sorted((u,v)))] += 1
    assert all(counts[e]==1 for e in combinations(range(-r,s),2))
    assert sorted(counts[v,apex] for v in range(-r,s))==[0]*(r-b)+[1]*b+[2]*s
    return edges


if __name__=='__main__':
    number = 0
    for t in range(2,31):
        for s in range((t+1)//2+1):
            if s>=2 and t<4:
                continue
            for b in range(min(t-s,t+t%2-2*s)+1):
                construct(t,s,b)
                number+=1
    print(number,'verified profiles')
