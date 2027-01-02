"""OpenAI Codex. Split the low outer panel at height 37/40."""
from inverse_edge_band32 import (Q,XS,V,W,FILE,OUT,DATA,json,reprice,panel,joined,
                                 shifted,rectangles,patch,NEW,SPLIT,extend,advance,interior)
from inverse_edge_peak import base,CERT,HIGH,PEAK,LOW
HALF=Q(37,40)
MID=FILE.with_name('inverse_edge_half32.json')

def part(s):
    rows=json.loads(MID.read_text())
    assert len(rows)==2 and {tuple(map(Q,r[0])) for r in rows}=={(t,HALF) for t in XS[-2:]}
    rows+=base()+json.loads(CERT.read_text())+json.loads(NEW.read_text())
    bot=Q('.9')
    rows+=[r for f in (OUT,DATA) for r in json.loads(f.read_text())
           if Q(r[0][0]) in XS[-3:] and Q(r[0][1])==bot]
    p=reprice(rows,s)
    floors={}
    a,b=XS[-2:]
    floors[a,b,bot,V]=min(panel(p,a,b,u,v,s) for u,v in ((bot,HALF),(HALF,V)))
    floors[a,b,V,W]=min(panel(p,a,b,u,v,s) for u,v in ((V,LOW),(LOW,W)))
    a,b=XS[-3:-1]
    floors[a,b,V,W]=panel(p,a,b,V,W,s)
    return floors


def outer(p):
    shifted()
    floors=rectangles(split_value=SPLIT)
    for improved in (patch(json.loads(NEW.read_text()),split_value=SPLIT),joined(p,SPLIT),part(SPLIT)):
        assert improved.keys()<=floors.keys()
        for cell,v in improved.items():
            floors[cell]=max(floors[cell],v)
    assert len(floors)==32
    for c,v in sorted(floors.items(),key=lambda z:z[1])[:6]:
        print('floor',tuple(map(str,c)),float(v),flush=True)
    return min(floors.values())

LEVEL=Q('.451944')

def check():
    assert __debug__ and LEVEL<SPLIT<Q('.452')
    p=interior()
    bound=outer(p)
    assert bound>LEVEL
    extend(advance(p))
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)

if __name__=='__main__':
    check()
