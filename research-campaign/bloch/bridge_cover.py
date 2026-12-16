"""Adaptive endpoint pricing for two-sided angular bridges."""
from weighted_cover import (Q,R,RAISED,THRESHOLD,sharp_cap,tiles,records,
    strips,corners,point_lower52,cell_lower,weighted,bound,hybrid,analytic)
from moving import moving
from bridges import bridge


def replay(target):
    assert __debug__ and target<=RAISED
    sharp_cap()
    d=Q('.974995')
    stripe=strips(d)
    assert len(stripe)==73 and stripe[0][0]>=RAISED
    cells=tiles()
    interior=[c for c in cells if not (Q('.05')<=c[0] and c[1]<=Q('.4') and d<=c[2])]
    nodes=sorted({k for c in interior for k in corners(c)})
    assert (len(cells),len(interior),len(nodes))==(1512,1162,1428)
    plain,conditional=records()
    p={k:point_lower52(plain[k],R) if k in plain else Q(-1) for k in nodes}
    def score(c):
        y=cell_lower(c,p)
        return max(y,moving(c,p)) if y<target else y
    def need():
        bad=[c for c in interior if score(c)<target]
        keys=sorted({k for c in bad for k in corners(c)})
        print(len(bad),len(keys),flush=True)
        return keys
    for t,v in need():
        k=(t,v)
        p[k]=max(p[k],weighted(k),bound(k),analytic(k))
        if Q('.05')<=t<=Q('.4') and d<=v:
            p[k]=max(p[k],RAISED)
        if k in conditional:
            r=conditional[k]
            p[k]=max(p[k],hybrid(r)+(RAISED-THRESHOLD)*sum(map(Q,r['lambda'])))
    for _ in range(2):
        keys=need()
        if not keys:
            break
        for k in keys:
            p[k]=max(bridge(k,p,axis) for axis in (0,1))
    scores=sorted((score(c),c) for c in interior)
    print(sum(x<target for x,c in scores))
    print([(float(x),tuple(map(str,c))) for x,c in scores[:8]],flush=True)
    assert scores[0][0]>=max(target,Q('.4486'))


if __name__=='__main__':
    replay(Q('.44859'))
