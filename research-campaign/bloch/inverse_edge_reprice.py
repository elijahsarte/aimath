"""OpenAI Codex. Continue disk exchange at seven endpoints of the 38-arc chain."""
from inverse_edge_long import (Q,HOT,original,price_grid,pack,json,Path,interval_passes,
                               GRID,NEW,CERT,read,improve,TemporaryDirectory,run,
                               comparisons,jet,cap)

BOOST=Path(__file__).with_suffix('.json')
IDS=(248,62,131,59,247,64,61)


def old():
    return original()|json.loads(HOT.read_text())|json.loads(NEW.read_text())|json.loads(CERT.read_text())


def generate():
    rows=old()
    data=read('shifted_circle52.json')
    out={}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(HOT.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i in IDS:
            seed=rows[str(i)]
            source=dict(data,extra=data['extra']+seed[3])
            updated=improve(i,seed[:3],source,exe,rounds=4,target=Q('.4521'))
            updated[3]=seed[3]+updated[3]
            out[str(i)]=updated
    return pack(out,GRID)


def prepare():
    data=json.loads(BOOST.read_text())
    assert __debug__ and set(map(int,data))==set(IDS) and data==pack(data,GRID)
    p=price_grid(GRID,old()|data)
    l=comparisons(p)
    assert len(p)==len(l)==38
    for i,(c,w,y) in enumerate(l):
        a,b=sorted((y,l[(i+1)%len(p)][2]))
        assert a<b and a*b>=0
        r=Q(round(834126+50000*b),10**6)
        if all(jet(a+(b-a)*j/6,a+(b-a)*(j+1)/6,r).d.a>0 for j in range(6)):
            top=cap(b,b,r)
            assert jet(b,b,r).x.a==top==jet(b,b,r).x.b
            l[i]=min(c,top),w,y
    return p,l
LEVEL=Q('.4520671618')
OFFSET=Q('.0160486301')


def check():
    p,l=prepare()
    assert all(c>LEVEL and 0<w<1 for c,w,_ in l)
    assert all(interval_passes(p,l,i,LEVEL,OFFSET) for i in range(38))
    print('shifted 38',LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    check()
