"""OpenAI Codex. Balance the two limiting shifted-circle arcs."""
from inverse_edge_integrate import Q,GRID,prepare,interval_passes,test

def candidate(p,l,t):
    lo,hi=17400000,17500000
    while hi-lo>1:
        mid=(lo+hi)//2
        if interval_passes(p,l,GRID.index(124),t,Q(mid,10**9)):
            hi=mid
        else:
            lo=mid
    offset=Q(hi,10**9)
    if all(interval_passes(p,l,GRID.index(i),t,offset) for i in (124,254)):
        return offset

if __name__=='__main__':
    assert __debug__
    p,l=prepare()
    lo,hi=452339000,452348000
    best=candidate(p,l,Q(lo,10**9))
    while hi-lo>1:
        mid=(hi+lo)//2
        offset=candidate(p,l,Q(mid,10**9))
        if offset:
            lo,best=mid,offset
        else:
            hi=mid
    print(lo,best,flush=True)
    assert test(p,l,Q(lo,10**9),best)>0
