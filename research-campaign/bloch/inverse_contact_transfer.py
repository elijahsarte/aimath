"""OpenAI Codex. Transfer the 1663/4000 supports to three nearby samples."""
from inverse_contact_refine import (Q,cap,cover,B,north,pair,exterior,
    region,finish,inside,base,INTERIOR,S,Path,json,UNIT,lower,symmetric)

FILE=Path(__file__).with_suffix('.json')
TARGET=Q('.452741')
DATA=(('.416',61,452793349997),('.4175',55,452865773242),('.418',54,452898182485))

def transfer(p):
    assert __debug__ and len(p)==28 and TARGET<INTERIOR<S<B
    rows=json.loads(FILE.read_text())
    p=p.copy()
    for row,(x,n,w) in zip(rows,DATA,strict=True):
        k=tuple(map(Q,row[0]))
        assert k==(Q(x),symmetric(Q(x))[0]) and 0<k[1]<1 and len(row[2])==n
        assert len(dict(row[1]))==len(row[1])
        assert all(0<=i<426+len(row[2]) for i,t in row[1])
        v=lower(row)*UNIT//1
        assert v==w and p[k]<Q(v,UNIT)<B
        p[k]=Q(v,UNIT)
    return p

def east(p):
    cap()
    p=transfer(p)
    assert cover(p,TARGET)==(46,6,None)
    print('transferred eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
