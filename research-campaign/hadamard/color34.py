"""OpenAI Codex. Resolve all fixed edges away from the large bipartite block."""
from wedge34 import instances,Counter
from shape_four import solve
from functools import lru_cache
from collections import defaultdict
from itertools import combinations


def assign(kinds,rows):
    # Fix all edges except pairs of types 2 and 3.
    need=[Counter(r) for r in rows]
    fixed=[[] for _ in rows]
    def visit(i):
        if i==23:
            yield [tuple(v)for v in fixed]
            return
        a=kinds[i]
        b=next((j for j,v in need[i].items() if v and {a,j}!={2,3}),None)
        if b is None:
            yield from visit(i+1)
            return
        pool=[j for j in range(i+1,23) if kinds[j]==b and need[j][a]]
        d=need[i][b]
        need[i][b]=0
        for chosen in combinations(pool,d):
            if any(j not in chosen and k in chosen and rows[j]==rows[k] and fixed[j]==fixed[k]
                   for j,k in combinations(pool,2)):continue
            for j in chosen:
                fixed[j].append(i)
                fixed[i].append(j)
                need[j][a]-=1
            yield from visit(i)
            for j in chosen:
                fixed[j].pop()
                fixed[i].pop()
                need[j][a]+=1
        need[i][b]=d
    yield from visit(0)



def sandwich(r,fixed,d,kinds):
    m=sum(d)//2
    assert m>0 and sum(d[5:13])==m==sum(d[13:])
    for s in (1,-1):
        w=[-h if s==-1 and i>=13 else h for i,h in enumerate(d)]
        H=[[m*((24-s*4*d[i])*(i==j)-1+4*(j in fixed[i]))+s*4*w[i]*w[j]
            for j in range(23)] for i in range(23)]
        x,N=solve(H,[m*v for v in r])
        gap=s*(sum(a*b for a,b in zip(x,r))-23*N)
        if gap<0:return False
        a=sorted(x[i] for i in range(5,13) for _ in range(d[i]))
        b=sorted((x[i] for i in range(13,23) for _ in range(d[i])),reverse=(s==1))
        cross=[u+s*v for u,v in zip(a,b)]
        loss=4*(m*sum(y*y for y in cross)-sum(cross)**2)
        if (3 if s==1 else 1)*m*gap*N<loss:return False
    return True


def kept(stats,filtered=True):
    for idx,(L,kinds,rows) in enumerate(instances()):
        r=[(4*(0,0,-1,1)[j]-1) for j in kinds]
        for fixed in assign(kinds,rows):
            stats['fixed']+=1
            d=[len(row)-len(f)for row,f in zip(rows,fixed)]
            assert not any(d[:5])
            for i,(a,row) in enumerate(zip(kinds,rows)):
                assert Counter(row)==Counter([kinds[j]for j in fixed[i]]+[5-a]*d[i])
                assert len(fixed[i])==len(set(fixed[i])) and all(i in fixed[j] for j in fixed[i])
            if not filtered or sandwich(r,fixed,d,kinds):
                stats['survive']+=1
                yield idx,r,fixed,d


def prepare(fixed,d):
    groups=defaultdict(list)
    for j,h in enumerate(d):
        if h:groups[(int(j>=13),h,fixed[j])].append(j)
    cells=sorted((len(v),h,c,v)for (c,h,_),v in groups.items())
    return tuple((t,h,c)for t,h,c,v in cells),[i for t,h,c,v in cells for i in v]


def branches(cells):
    (n,d,color),*other=cells
    pools=[(n-1,d,color)]+other
    def visit(i,left,keep,removed,chosen,offset):
        if i==len(pools):
            if not left:
                yield tuple(sorted(keep)),removed,chosen
            return
        t,h,c=pools[i]
        for p in range((0 if c==color else min(left,t))+1):
            more=keep[:]
            sel=list(range(offset,offset+p))
            if p<t:more.append((t-p,h,c,offset+p))
            if p and h>1:more.append((p,h-1,c,offset))
            yield from visit(i+1,left-p,more,removed+sel if h==1 else removed,chosen+sel,offset+t)
    yield from visit(0,d,[],[],[],1)


@lru_cache(None)
def size(cells):
    if not cells:return 1
    return sum(size(tuple((t,h,c)for t,h,c,a in keep))for keep,_,_ in branches(cells))


def audit():
    stats=Counter()
    out=Counter()
    sizes=[]
    for i,r,f,d in kept(stats):
        out[i]+=1
        sizes.append(size(prepare(f,d)[0]))
    assert stats=={'fixed':373,'survive':136} and len(out)==83 and sum(sizes)==7069889
    print(stats,len(out),sum(sizes))


if __name__=='__main__':audit()
