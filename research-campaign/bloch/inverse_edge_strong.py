"""OpenAI Codex. Direct coverage of the angular complement at the raised split."""
from inverse_edge_hot import LEVEL as SPLIT,check as shifted
from inverse_edge_strip import Q,FILE,DATA,OUT,json,levels,reprice,cap,interval_lower,V,W,band,LEFT,XS
from inverse_slope_cover import slope,THIRTEEN,P1,bounds,bound

LEVEL=Q('.451757')


def rectangles():
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert LEVEL<SPLIT<=band() and W==Q(39,40) and V==Q(19,20)
    rows=json.loads(FILE.read_text())
    assert len(rows)==7 and {tuple(map(Q,r[0])) for r in rows}=={(t,W) for t in XS}|{LEFT}
    extra=json.loads(DATA.read_text())+json.loads(OUT.read_text())+rows
    cells,p=levels(SPLIT)
    p.update(reprice(extra,SPLIT))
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
                return SPLIT
            return interval_lower(p[a,z],p[b,z],cap((a,b,z,z),0),b-a)
        lines={v:line(v) for v in grid}
        for u,v in zip(grid,grid[1:]):
            assert u<v and (a,b,u,v) not in floors
            floors[a,b,u,v]=interval_lower(lines[u],lines[v],cap((a,b,u,v),1),v-u)
    assert len(floors)==32 and LEVEL<min(floors.values())<LEVEL+Q('.000001')
    assert min(floors,key=floors.get)==(Q(2,5),Q(17,40),W,Q(1))
    return floors


def check():
    shifted()
    floors=rectangles()
    print('shifted, band, strips',LEVEL,float(min(floors.values())),flush=True)


if __name__=='__main__':
    check()
