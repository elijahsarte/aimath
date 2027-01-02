"""OpenAI Codex. Choose a distinct radius on each support segment."""
from inverse_edge_spline import (Q,HOT,KEYS,pack,CHAIN,json,original,price_grid,
    sharpen,refine,SPECIAL,interval_passes,params,gain,cost,THRESHOLD,jet,split,correction,compare)


def adaptive(a,w,n=16):
    assert 0<a<w<Q('.17')
    top=Q('.834126')
    peak=jet(Q(0),Q(0),top).x
    assert peak.a==peak.b
    c=peak.a
    parts=[]
    for x,y in split(Q(0),a,n):
        b=top if not x else top-Q(round(Q(55000)*(x+y)/2),10**6)
        shape=jet(-w,Q(0),b)
        assert shape.d.a>0 and shape.dd.a>0
        def upper(t):
            h=-t+t**3/6
            p=jet(h,h,b).x
            assert p.a==p.b
            return p.a
        u,v=c-upper(x),c-upper(y)
        assert 0<=u<v
        parts.append((x,y,u,(v-u)/(y-x)))
    return c,parts


LEVEL=Q('.4518093863')
OFFSET=Q('.0178333036877')
PAIRS={1:(Q('.028341535'),Q('.140745995')),
       2:(Q('.040287152'),Q('.040968933'))}


def check():
    compare(adaptive,LEVEL,OFFSET,PAIRS)


if __name__=='__main__':
    check()
