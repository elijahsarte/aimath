"""OpenAI Codex. Completion recurrence retaining arbitrary neighbor types."""
from collections import Counter,defaultdict
from functools import lru_cache


def initial(types,rows):
    classes=defaultdict(list)
    for j,(a,row) in enumerate(zip(types,rows)):
        if row:classes[(a,tuple(sorted(row)))].append(j)
    ordered=sorted((len(v),len(r),a,r,v)for (a,r),v in classes.items())
    return tuple(q[:4]for q in ordered),[i for *_,v in ordered for i in v]


def branches(cells):
    (n,d,color,row),*other=cells
    pools=[(n-1,d,color,row)]+other
    remaining=Counter(row)
    def visit(i,left,keep,removed,chosen,offset):
        if i==len(pools):
            if not left:yield tuple(sorted(keep)),removed,chosen
            return
        t,h,c,r=pools[i]
        maximum=min(remaining[c],t) if color in r else 0
        for p in range(maximum+1):
            more=keep[:]
            sel=list(range(offset,offset+p))
            if p<t:more.append((t-p,h,c,r,offset+p))
            if p and h>1:
                dec=list(r)
                dec.remove(color)
                more.append((p,h-1,c,tuple(dec),offset))
            remaining[c]-=p
            yield from visit(i+1,left-p,more,removed+sel if h==1 else removed,chosen+sel,offset+t)
            remaining[c]+=p
    yield from visit(0,d,[],[],[],1)


@lru_cache(maxsize=30000)
def size(cells):
    if not cells:return 1
    return sum(size(tuple(x[:4]for x in keep))for keep,_,_ in branches(cells))


def audit():
    from color34 import kept,prepare,size as bip
    count=0
    for i,r,fixed,d in kept(Counter(),filtered=False):
        cells,order=prepare(fixed,d)
        typed=tuple((t,h,c,(1-c,)*h)for t,h,c in cells)
        assert size(typed)==bip(cells)
        count+=1
    assert count==373
    print(count,size.cache_info())


if __name__=='__main__':audit()
