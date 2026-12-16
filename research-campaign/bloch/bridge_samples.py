"""Resolve two vulnerable coordinates at the .44858 threshold."""
from weighted_cover import Q,R,RAISED,THRESHOLD,records,weighted,hybrid,point_lower52
from bridges import bridge


def trial():
    assert __debug__
    a,b=records()
    def price(k):
        x=weighted(k)
        if k in a:
            x=max(x,point_lower52(a[k],R))
        if k in b:
            r=b[k]
            x=max(x,hybrid(r)+(RAISED-THRESHOLD)*sum(map(Q,r['lambda'])))
        return x
    for t,v,lo,hi in [
        (Q(49,8000),Q('.6'),Q('.004'),Q('.00825')),
        (Q(183,16000),Q('.9'),Q('.010375'),Q('.0140625'))]:
        p={(x,v):price((x,v)) for x in [lo,t,hi]}
        y=bridge((t,v),p,0)
        print(t,v,float(p[t,v]),float(y))
        assert p[t,v]<Q('.448582')<RAISED<y


if __name__=='__main__':
    trial()
