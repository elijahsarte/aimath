"""OpenAI Codex. Refine the final vertical strip with an affine rotation."""
from inverse_edge_chord import LEVEL as SPLIT,check as shifted
from inverse_edge_strip import Q,FILE,DATA,OUT,json,levels,reprice,cap,interval_lower,V,W,band,LEFT,XS
from inverse_slope_cover import slope,THIRTEEN,P1,bounds,bound

from inverse_slope_cover import J,I,P0,P1
from inverse_moment_cap import split

LEVEL=Q(".451775")


def adjusted(a,b,d,e,beta):
    assert 0<a<b<=Q(".425") and W<=d<e<=1
    t=J(I(a,b))
    v=J(I(d,e),1)
    x=t*t
    w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
    w2=(1+x)*(1-v)/(4*(1-x*v))
    w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
    total=0
    for w,h in ((w1,J(-beta)),(w2,J(-beta)),(w3,2*t/(1+x*v*v)-beta)):
        total+=P0*w.dd.mag()+P1*(2*w.d*h.x+w.x*h.d).mag()
        total+=max(Q(0),w.x.b)*Q('1.769')*h.x.mag()**2
    return total


def top(p,a,b,n=8,*,split_value=SPLIT):
    coeff=cap((a,b,W,W),0)
    def at(t):
        return (p[a,W]*(b-t)+p[b,W]*(t-a))/(b-a)-coeff*(t-a)*(b-t)/2
    floors=[]
    for x,y in split(a,b,n):
        lo=interval_lower(at(x),at(y),coeff,y-x)
        beta=(x+y)/2-Q('.12')
        k=max(adjusted(x,y,d,e,beta) for d,e in split(W,Q(1),3))
        floors.append(interval_lower(lo,split_value,k,1-W))
    return min(floors)


def rectangles(*,split_value=SPLIT):
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert LEVEL<split_value<=band() and W==Q(39,40) and V==Q(19,20)
    return _prices(split_value)


def sharper_rectangles(*,split_value):
    from inverse_anchor_cap import ceiling
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert LEVEL<split_value<=ceiling() and W==Q(39,40) and V==Q(19,20)
    return _prices(split_value)


def _prices(split_value):
    rows=json.loads(FILE.read_text())
    assert len(rows)==7 and {tuple(map(Q,r[0])) for r in rows}=={(t,W) for t in XS}|{LEFT}
    extra=json.loads(DATA.read_text())+json.loads(OUT.read_text())+rows
    cells,p=levels(split_value)
    p.update(reprice(extra,split_value))
    xs=[Q(j,40) for j in range(3,18) if j!=9]
    assert cells==[(a,b,Q('.9'),V) for a,b in zip(xs,xs[1:])]+[(Q('.075'),Q('.1'),Q('.8'),Q('.9'))]
    floors={}
    for i,(a,b,d,e) in enumerate(cells):
        grid=[d,e]
        if i<13:
            if i>=8:
                grid.append(W)
            grid.append(Q(1))
        def line(z):
            if z==1:
                return split_value
            return interval_lower(p[a,z],p[b,z],cap((a,b,z,z),0),b-a)
        lines={v:line(v) for v in grid}
        for u,v in zip(grid,grid[1:]):
            assert u<v and (a,b,u,v) not in floors
            floors[a,b,u,v]=interval_lower(lines[u],lines[v],cap((a,b,u,v),1),v-u)
    assert len(floors)==32
    for a,b in zip(XS,XS[1:]):
        key=a,b,W,Q(1)
        floors[key]=max(floors[key],top(p,a,b,split_value=split_value))
    return floors


def check():
    assert __debug__ and LEVEL<SPLIT
    shifted()
    floors=rectangles()
    print('minimum',float(min(floors.values())),min(floors,key=floors.get),flush=True)
    assert LEVEL<min(floors.values())
    print("shifted and angular",LEVEL,float(min(floors.values())),flush=True)


if __name__=="__main__":
    check()
