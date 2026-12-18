"""OpenAI Codex. Interior angular prices independent of the antipodal bound."""
from inverse_slope_cover import Q,cap,corners,bridge,cell_lower,records,point_lower52,R
from inverse_slope_cover import slope,THIRTEEN,P1,bounds,bound,tiles,WIDTH,included,interval_lower


def score(c,p):
    a,b,d,e=c
    x,y,z,w=[p[k] for k in corners(c)]
    lo=interval_lower(x,z,cap((a,b,d,d),0),b-a)
    hi=interval_lower(y,w,cap((a,b,e,e),0),b-a)
    vt=interval_lower(lo,hi,cap(c,1),e-d)
    lo=interval_lower(x,y,cap((a,a,d,e),1),e-d)
    hi=interval_lower(z,w,cap((b,b,d,e),1),e-d)
    return max(cell_lower(c,p),vt,interval_lower(lo,hi,cap(c,0),b-a))


def replay(target, *, prices=None):
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    cells=sorted(tiles())
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    interior=[c for c in cells if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==1512 and len(interior)==828
    assert max(c[3] for c in interior)==Q('.9')
    nodes=sorted({k for c in interior for k in corners(c)})
    plain,_=records()
    assert all((Q(r["t"]),Q(r["v"]))==k for k,r in plain.items())
    p={k:(point_lower52(plain[k],R) if k in plain else Q(-1)) for k in nodes}
    print('nodes',len(p),flush=True)
    weak=interior
    for i in range(3):
        weak=[c for c in weak if cell_lower(c,p)<target and score(c,p)<target]
        print('round',i,len(weak),flush=True)
        if i<2:
            for k in sorted({k for c in weak for k in corners(c)}):
                p[k]=max(bridge(k,p,axis) for axis in (0,1))
    if prices is not None:
        assert not prices
        prices.update(p)
    return {c:score(c,p) for c in weak}


if __name__=='__main__':
    weak=replay(Q('.4515'))
    for c,v in sorted(weak.items(),key=lambda row:row[1]):
        print(*map(str,c),v*10**12//1,flush=True)
