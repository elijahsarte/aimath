"""Weighted Parseval refinement of the extended cover."""
from weighted import weighted
from angle_cover import (tiles,records,Q,corners,hybrid,THRESHOLD,RAISED,
                         R,point_lower52,cell_lower,analytic)
from antipodal_strip import strips
from curvature import interpolate,sharp_cap
from moving import envelope
from tangent import bound


def segment(x,X,y,M):
    assert 0<=x<=X and X>0
    return RAISED+(y-RAISED)*x/X-M*x*(X-x)/2


def refined(target):
    assert __debug__ and target<=RAISED
    sharp_cap()
    cells=tiles()
    plain,conditional=records()
    d=Q('.974995')
    stripe=strips(d)
    assert len(stripe)==73 and stripe[0][0]>=RAISED
    interior=[c for c in cells if not (Q('.05')<=c[0] and c[1]<=Q('.4') and d<=c[2])]
    nodes=sorted({k for c in interior for k in corners(c)})
    print(len(cells),len(interior),len(nodes),flush=True)
    p={k:(point_lower52(plain[k],R) if k in plain else Q(-1)) for k in nodes}
    def weak():
        return [c for c in interior if cell_lower(c,p)<target]
    def need():
        bad=weak()
        keys=sorted({k for c in bad for k in corners(c)})
        print(len(bad),len(keys),flush=True)
        return keys
    for k in need():
        p[k]=max(p[k],weighted(k),analytic(k),bound(k))
        if k in conditional:
            r=conditional[k]
            p[k]=max(p[k],hybrid(r)+(RAISED-THRESHOLD)*sum(map(Q,r['lambda'])))
    for t,v in need():
        if p[t,v]>=target and t>Q('.08') and v<Q('.9'):
            continue
        if Q('.05')<=t<=Q('.4') and d<=v:
            p[t,v]=max(p[t,v],RAISED)
        X=sorted(x for x,w in nodes if w==v and t<x<=min(Q('.1'),max(4*t,Q('.025'))))
        Y=sorted((w for x,w in nodes if x==t and Q('.7')<=w<v),reverse=True)
        for a in X:
            if p[a,v]>p[t,v]:
                p[t,v]=max(p[t,v],segment(t,a,p[a,v],envelope((Q(0),a,v,v),0)))
        for b in Y:
            if p[t,b]>p[t,v]:
                p[t,v]=max(p[t,v],segment(1-v,1-b,p[t,b],envelope((t,t,b,Q(1)),1)))
    bad=set(weak())
    print("refine",len(bad),flush=True)
    scores=sorted((max(cell_lower(c,p),interpolate(c,p) if c in bad else Q(-1)),c) for c in interior)
    print("remaining",sum(x<target for x,c in scores),flush=True)
    print([(float(x),tuple(map(str,c))) for x,c in scores[:10]],flush=True)
    assert scores[0][0]>=target


if __name__=="__main__":
    refined(Q('.448575'))
