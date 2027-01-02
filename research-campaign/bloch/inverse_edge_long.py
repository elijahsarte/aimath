"""OpenAI Codex. Three additional reflected pairs on the shifted circle."""
from inverse_edge_chain import (Q,HOT,original,price_grid,pack,json,Path,interval_passes,
                                NODES,NEW,joint,read,improve,TemporaryDirectory,run,
                                comparisons,jet,cap)

CERT=Path(__file__).with_suffix('.json')
GRID=tuple(sorted((*NODES,117,123,131,137,267,495)))


def generate():
    rows=original()|json.loads(HOT.read_text())|json.loads(NEW.read_text())
    data=read('shifted_circle52.json')
    seeds={57:joint(rows['54'],rows['59'],Q(2,5)),61:joint(rows['59'],rows['62'],Q(1,3)),
           247:joint(rows['248'],rows['246'])}
    out={}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(HOT.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i,seed in seeds.items():
            source=dict(data,extra=data['extra']+seed[3])
            updated=improve(i,seed[:3],source,exe,rounds=7,target=Q('.4521'))
            updated[3]=seed[3]+updated[3]
            out[str(i)]=updated
    return pack(out,GRID)


def prepare():
    data=json.loads(CERT.read_text())
    assert __debug__ and set(map(int,data))=={57,61,247} and data==pack(data,GRID)
    rows=original()|json.loads(HOT.read_text())|json.loads(NEW.read_text())|data
    p=price_grid(GRID,rows)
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


LEVEL=Q('.4520197492')
OFFSET=Q('.0161766039')


def check():
    p,l=prepare()
    assert all(c>LEVEL and 0<w<1 for c,w,_ in l)
    assert all(interval_passes(p,l,i,LEVEL,OFFSET) for i in range(38))
    print('shifted 38',LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    check()
