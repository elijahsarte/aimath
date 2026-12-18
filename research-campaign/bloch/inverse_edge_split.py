"""OpenAI Codex. Separate the target and the antipodal case split."""
from inverse_edge_strip import Q,FILE,DATA,OUT,json,levels,reprice,cap,interval_lower,V,W,band,LEFT,XS
from inverse_edge_integral import LEVEL as SPLIT,check as shifted
from inverse_slope_cover import slope,THIRTEEN,P1,bounds,bound

LEVEL=Q('.451657')


def check():
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert LEVEL<SPLIT<=band()
    shifted()
    rows=json.loads(FILE.read_text())
    assert len(rows)==7 and {tuple(map(Q,r[0])) for r in rows}=={(t,W) for t in XS}|{LEFT}
    extra=json.loads(DATA.read_text())+json.loads(OUT.read_text())+rows
    cells,p=levels(SPLIT)
    p.update(reprice(extra,SPLIT))
    xs=[Q(j,40) for j in range(3,18) if j!=9]
    assert cells==[(a,b,Q('.9'),V) for a,b in zip(xs,xs[1:])]+[(Q('.075'),Q('.1'),Q('.8'),Q('.9'))]
    floors=[]
    for i,c in enumerate(cells):
        a,b,d,e=c
        def line(z):
            return interval_lower(p[a,z],p[b,z],cap((a,b,z,z),0),b-a)
        mid=line(e)
        floors.append(interval_lower(line(d),mid,cap(c,1),e-d))
        if i==13:
            continue
        if i>=8:
            high=line(W)
            floors.append(interval_lower(mid,high,cap((a,b,V,W),1),W-V))
            mid,e=high,W
        floors.append(interval_lower(mid,SPLIT,cap((a,b,e,Q(1)),1),1-e))
    assert len(floors)==32 and LEVEL<min(floors)<LEVEL+Q('.000001')
    print('shifted, band, strips',LEVEL,float(min(floors)),flush=True)


if __name__=='__main__':
    check()
