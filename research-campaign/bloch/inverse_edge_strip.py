"""OpenAI Codex. Upper angular comparison with extra prices and a tangent."""
from inverse_top_strip import Q,Path,json,HERE,W,cap,interval_lower,reprice,V,OUT,trial,DATA
from inverse_slope_finish import levels,corners
from inverse_strip_refine import generate,refine,FROM
from inverse_angular_run import band

FILE=Path(__file__).with_suffix('.json')
T=Q('.4515')
XS=[Q(j,40) for j in range(12,18)]
LEFT=Q(3,40),Q('.8')


def propose():
    new=generate([(t,W) for t in XS[:2]]+[LEFT],rounds=12,target=FROM)
    return new+list(refine(json.loads(HERE.read_text()),rounds=16))


def check():
    assert __debug__ and T<=band()
    rows=json.loads(FILE.read_text())
    assert len(rows)==7 and {tuple(map(Q,r[0])) for r in rows}=={(t,W) for t in XS}|{LEFT}
    extra=json.loads(DATA.read_text())+json.loads(OUT.read_text())+rows
    floors=list(trial(T,extra))
    assert len(floors)==14
    assert [i for i,x in enumerate(floors) if x<T]==[8,9,10,11,12]
    cells,p=levels(T)
    p.update(reprice(extra,T))
    for a,b,c in zip(XS[:-1],XS[1:],cells[8:13],strict=True):
        assert c==(a,b,Q('.9'),V)
        lower,mid,high=(interval_lower(p[a,y],p[b,y],cap((a,b,y,y),0),b-a) for y in (Q('.9'),V,W))
        lo=interval_lower(lower,mid,cap(c,1),V-Q('.9'))
        hi=interval_lower(mid,high,cap((a,b,V,W),1),W-V)
        top=high-cap((a,b,W,Q(1)),1)*(1-W)**2/2
        print(a,b,*map(float,(lo,hi,high,top)),flush=True)
        assert min(lo,hi)>=T
        if b<=Q(3,8):
            assert top>=T
        else:
            assert high-20*(1-W)**3/6>=T>top
    print('strips except last two tangents pass',T,flush=True)


if __name__=='__main__':
    check()
