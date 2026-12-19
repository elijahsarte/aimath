"""OpenAI Codex. Search only for offsets, exact integrated replay for acceptance."""
from inverse_clip import Q,GRID,prepare,test,price,isqrt

def margin(p,l,g,T,offset):
    i=GRID.index(g)
    c,w,_=l[i]
    reach=Q(0)
    for j in (i,(i+1)%len(p)):
        gap=price(p,j,T)+offset*l[j][2]-T
        u=min(Q(2),max(0,2*gap/(c-T)))
        d=Q(isqrt(int(u*10**24)),10**12)
        reach+=d*(1+u/24+3*u*u/640)
    return reach-w

def search(p,l,t):
    lo,hi=1980000,2080000
    while hi-lo>1:
        mid=(lo+hi)//2
        o=Q(mid,10**8)
        if all(margin(p,l,g,t,o)>0 for g in (97,120,123,124,127,130,131,142)):
            hi=mid
        else:
            lo=mid
    o=Q(hi,10**8)
    if all(margin(p,l,g,t,o)>0 for g in (97,120,123,124,127,130,131,142,275,470)):
        return o

if __name__=='__main__':
    assert __debug__
    p,l=prepare()
    lo,hi=45275000,45285000
    while hi-lo>1:
        mid=(lo+hi)//2
        o=search(p,l,Q(mid,10**8))
        if o:lo=mid
        else:hi=mid
    target=Q(lo,10**8)
    offset=search(p,l,target)
    print(target,offset,flush=True)
    assert offset and test(p,l,target,offset)>0
