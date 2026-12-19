"""OpenAI Codex. Two additional symmetric samples and contact tests."""
from inverse_contact_five import Q,S,UNIT,EAST,B,Path,json,passes,exterior,finish,inside,base
from inverse_contact_five import lower,symmetric,fingerprint
from inverse_clip_cells import score,cell_lower,corners,included,tiles,WIDTH

FILE=Path(__file__).with_suffix('.json')
LEVEL=Q('.45272')

def pair(p):
    assert __debug__ and LEVEL<S<B and len(p)==26
    p=p.copy()
    rows=json.loads(FILE.read_text())
    for row,x,v in zip(rows,('.4175','.418'),(452810705051,452834840411),strict=True):
        k=tuple(map(Q,row[0]))
        assert k==(Q(x),symmetric(Q(x))[0]) and 0<k[1]<1
        assert len(dict(row[1]))==len(row[1]) and len(row[2])==54
        assert all(0<=i<426+len(row[2]) for i,w in row[1])
        assert lower(row)*UNIT//1==v
        p[k]=Q(v,UNIT)
        print('reflection',x,v,flush=True)
    assert len(p)==28 and all(v<B for v in p.values())
    assert passes(EAST,p,LEVEL,28)==(56,None)
    print('east passes',LEVEL,flush=True)
    return p

def region(p):
    assert fingerprint(p)=='0c8d71ee2d2205571a71ff503e71b484410d150ae432f722466baab12c4ea985'
    assert WIDTH==Q(3,40)
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828 and LEVEL<S
    assert {k for c in cells for k in corners(c)}==set(p)
    p={k:Q(v*UNIT//1,UNIT) for k,v in p.items()}
    left=[c for c in cells if cell_lower(c,p)<LEVEL and score(c,p)<LEVEL]
    print('left',len(left),flush=True)
    west=[tuple(map(Q,r))for r in [('.075','.3','.9','1'),('.075','.1','.8','.9')]]
    assert len(left)==13
    for i,c in enumerate(west+left):
        x,y,a,b=c
        q={k:v for k,v in p.items() if x-Q(1,20)<=k[0]<=y+Q(1,20)
           and a-Q(1,20)<=k[1]<=b+Q(1,20) and (3-k[0]**2)*k[0]**2*k[1]<=1-3*k[0]**2}
        assert all(v<B for v in q.values())
        n,failure=passes(c,q,LEVEL,16)
        print('contact',tuple(map(str,c)),len(q),n,failure,flush=True)
        assert n==(10 if i==0 else 1) and failure is None

if __name__=='__main__':
    assert __debug__
    pair(exterior())
    region(finish(inside(base())))
    print('conditional comparison',LEVEL)
