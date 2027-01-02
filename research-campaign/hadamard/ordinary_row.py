"""OpenAI Codex. Solve one ordinary row against a fixed exceptional corner."""
from functools import lru_cache
from itertools import combinations

powers=tuple(32**i for i in range(5))
def code(mask):
    return sum(p for i,p in enumerate(powers)if mask>>i&1)

@lru_cache(512)
def half(cols):
    sums=[set() for _ in range(len(cols)+1)]
    sums[0].add(0)
    for i,m in enumerate(cols):
        z=code(m)
        for j in range(i,-1,-1):
            sums[j+1].update(a+z for a in sums[j])
    return sums

@lru_cache(32768)
def extend(exc,c,X,cols,mask,neighbors):
    pos=tuple((mask>>j&1)==(s>0) for j,(s,d)in enumerate(c))
    need=13-sum(pos)
    target=[]
    for i,(s,d)in enumerate(exc):
        # |positive in row and signed exceptional row i|
        v=(23+3+4+3*s+s*(4*(i in neighbors)-1))
        assert v%4==0
        target.append(v//4-sum(z>0 and b for z,b in zip(X[i],pos)))
    if min(target)<0 or max(target)>need:return False
    want=sum(t*p for t,p in zip(target,powers))
    left,right=half(cols[:9]),half(cols[9:])
    for a in range(max(0,need-9),min(9,need)+1):
        u,v=sorted((left[a],right[need-a]),key=len)
        if any(want-x in v for x in u):return True
    return False

if __name__=='__main__':
    from stub_joint import records,both,Counter
    seen=set()
    hist=Counter()
    for profile,e,o,dual,graphs,leaf,h,lo,hi in records():
        if profile!=14:continue
        for A in graphs:
            for w in dual:
                if (e,o,w,A)in seen:continue
                seen.add((e,o,w,A))
                for X,cols,B,rows in both(e,o,w,A)[::100]:
                    for m in set(rows):
                        deg=2*m.bit_count()-3
                        for size in range(1+deg):
                            for n in combinations(range(5),size):
                                if any(e[i][1]==0 for i in n):continue
                                hist[deg,size,extend(e,w[0],X,cols,m,n)]+=1
    print(hist,extend.cache_info())
