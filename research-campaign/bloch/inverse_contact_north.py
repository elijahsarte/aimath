"""OpenAI Codex. Separate eastern and interior contact thresholds."""
from inverse_contact_two import (Path,Q,UNIT,lower,symmetric,json,B,S,passes,EAST,
    pair,exterior,finish,inside,base,fingerprint,WIDTH,tiles,included,corners,cell_lower,score)

FILE=Path(__file__).with_suffix('.json')
LEVEL=Q('.452725')
INTERIOR=Q('.452758')

def north(p):
    assert __debug__ and LEVEL<INTERIOR<S<B and len(p)==28
    row=json.loads(FILE.read_text())
    key=tuple(map(Q,row[0]))
    x=Q(52,125)
    assert key==(x,symmetric(x)[0]) and 0<key[1]<1
    assert len(dict(row[1]))==len(row[1]) and len(row[2])==52
    assert all(0<=i<426+len(row[2]) for i,w in row[1])
    v=lower(row)*UNIT//1
    assert v==452763563354 and p[key]<Q(v,UNIT)<B
    p=p.copy()
    p[key]=Q(v,UNIT)
    assert passes(EAST,p,LEVEL,32)==(93,None)
    print('eastern passes',LEVEL,flush=True)
    return p

def region(p):
    assert fingerprint(p)=='0c8d71ee2d2205571a71ff503e71b484410d150ae432f722466baab12c4ea985'
    assert WIDTH==Q(3,40)
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828 and INTERIOR<S
    assert {k for c in cells for k in corners(c)}==set(p)
    p={k:Q(v*UNIT//1,UNIT) for k,v in p.items()}
    left=[c for c in cells if cell_lower(c,p)<INTERIOR and score(c,p)<INTERIOR]
    print('left',len(left),flush=True)
    west=[tuple(map(Q,r))for r in [('.075','.3','.9','1'),('.075','.1','.8','.9')]]
    assert len(left)==25
    for i,c in enumerate(west+left):
        x,y,a,b=c
        q={k:v for k,v in p.items() if x-Q(1,20)<=k[0]<=y+Q(1,20)
           and a-Q(1,20)<=k[1]<=b+Q(1,20) and (3-k[0]**2)*k[0]**2*k[1]<=1-3*k[0]**2}
        assert all(v<B for v in q.values())
        n,failure=passes(c,q,INTERIOR,16)
        print('contact',tuple(map(str,c)),len(q),n,failure,flush=True)
        expected={0:10,22:2,25:0}.get(i,1)
        assert n==expected and failure is None


if __name__=='__main__':
    assert __debug__
    north(pair(exterior()))
    region(finish(inside(base())))
    print('conditional comparison',LEVEL)
