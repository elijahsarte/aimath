"""OpenAI Codex. Joint shifted, band and upper-strip comparisons at .451577."""
from inverse_edge_strip import (Q,FILE,DATA,OUT,json,levels,reprice,cap,interval_lower,
                                V,W,band,LEFT,XS)
from inverse_edge_midpoint import check as tangent
from inverse_edge_offset import OFFSET
from inverse_renew import prepared,test
from inverse_moment_cap import split

LEVEL=Q('.451577')


def check():
    assert __debug__ and band()>=LEVEL
    p,l=prepared()
    assert test(p,l,LEVEL,LEVEL,OFFSET)
    tangent()
    rows=json.loads(FILE.read_text())
    assert len(rows)==7 and {tuple(map(Q,r[0])) for r in rows}=={(t,W) for t in XS}|{LEFT}
    extra=json.loads(DATA.read_text())+json.loads(OUT.read_text())+rows
    cells,p=levels(LEVEL)
    p.update(reprice(extra,LEVEL))
    xs=[Q(j,40) for j in range(3,18) if j!=9]
    assert cells==[(a,b,Q('.9'),V) for a,b in zip(xs,xs[1:])]+[(Q('.075'),Q('.1'),Q('.8'),Q('.9'))]
    for i,c in enumerate(cells):
        a,b,d,e=c
        def line(z):
            return interval_lower(p[a,z],p[b,z],cap((a,b,z,z),0),b-a)
        mid=line(e)
        lo=interval_lower(line(d),mid,cap(c,1),e-d)
        assert lo>=LEVEL
        if i<8:
            assert mid-cap((a,b,V,Q(1)),1)*(1-V)**2/2>=LEVEL
        if 8<=i<=10:
            high=line(W)
            assert interval_lower(mid,high,cap((a,b,V,W),1),W-V)>=LEVEL
            n=12 if i==9 else 1
            K=max(cap((x,y,W,Q(1)),1) for x,y in split(a,b,n))
            top=high-K*(1-W)**2/2
            if i==9:
                assert high-cap((a,b,W,Q(1)),1)*(1-W)**2/2<LEVEL
            print(i,float(top),flush=True)
            assert top>=LEVEL
    print('shifted, band, strips',LEVEL,flush=True)


if __name__=='__main__':
    check()
