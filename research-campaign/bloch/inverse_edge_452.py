"""OpenAI Codex. Combine 38 shifted arcs, the band, 32 rectangles and 828 interior cells."""
from inverse_edge_half32 import (Q,XS,V,W,FILE,OUT,DATA,json,reprice,panel,joined,
                                 rectangles,patch,NEW,extend,advance,interior,part)
from inverse_edge_reprice import LEVEL as SPLIT,check as shifted

LEVEL=Q('.452')
AUX=FILE.with_name('inverse_edge_452.json')


def repair(s):
    rows=json.loads(AUX.read_text())
    bot=Q('.9')
    a,b,c,d=XS[1:5]
    assert (a,b,c,d)==(Q(13,40),Q(7,20),Q(3,8),Q(2,5))
    assert len(rows)==4 and {tuple(map(Q,r[0])) for r in rows}=={(a,bot),(a,V),(b,bot),(d,V)}
    keys={(b,V),(c,bot),(c,V),(d,bot)}
    stored=[r for f in (OUT,DATA) for r in json.loads(f.read_text()) if tuple(map(Q,r[0])) in keys]
    assert len(stored)==4 and {tuple(map(Q,r[0])) for r in stored}==keys
    p=reprice(rows+stored,s)
    return {(x,y,bot,V):panel(p,x,y,bot,V,s,n=2) for x,y in ((a,b),(c,d))}


def outer(p):
    shifted()
    floors=rectangles(split_value=SPLIT)
    for extra in (patch(json.loads(NEW.read_text()),split_value=SPLIT),
                  joined(p,SPLIT),part(SPLIT),repair(SPLIT)):
        assert extra.keys()<=floors.keys()
        for c,v in extra.items():
            floors[c]=max(floors[c],v)
    assert len(floors)==32
    for c,v in sorted(floors.items(),key=lambda z:z[1])[:6]:
        print('floor',tuple(map(str,c)),float(v),flush=True)
    assert min(floors.values())>LEVEL
    return min(floors.values())


def check():
    assert __debug__ and LEVEL==Q('.452')<SPLIT
    p=interior()
    outer(p)
    extend(advance(p))
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
