"""OpenAI Codex. Five symmetric support certificates near the eastern minimum."""
from inverse_contact_real import Q,S,json,Path,lower,symmetric
from inverse_contact_global import finish,inside,base,outer,outside,EAST,passes,B
from inverse_clip_global import fingerprint

FILE=Path(__file__).with_suffix('.json')
LEVEL=Q('.45267')
UNIT=10**12
FLOORS=(452690090203,452677432600,452690134562,452746563020,452838629701)

def east(p):
    assert __debug__ and LEVEL<S<B
    p=p.copy()
    assert len(p)==22
    rows=json.loads(FILE.read_text())
    for row,x,v in zip(rows,('.416','.417','.4185','.420','.4215'),FLOORS,strict=True):
        k=tuple(map(Q,row[0]))
        assert k==(Q(x),symmetric(Q(x))[0]) and 0<k[1]<1
        assert len(dict(row[1]))==len(row[1])
        assert all(0<=i<426+len(row[2]) for i,w in row[1])
        assert lower(row)*UNIT//1==v
        p[k]=Q(v,UNIT)
        print('reflection',x,v,flush=True)
    assert len(p)==26 and all(v<B for v in p.values())
    assert passes(EAST,p,LEVEL,24)==(90,None)
    print('east passes',LEVEL,flush=True)
    return p

def exterior():
    panels=outside()
    a,b,d,e=EAST
    rest=[v for (x,y,u,z),v in panels.items() if not (a<=x<y<=b and d<=u<z<=e)]
    assert len(rest)==17 and min(rest)>LEVEL
    print('rest trillionths',min(rest)*UNIT//1,flush=True)
    return east(outer(panels))

INTERIOR=Q('.452685')
def west(p):
    from inverse_clip_cells import WIDTH
    assert WIDTH==Q(3,40)
    for r,m,n in [(('.075','.3','.9','1'),47,9), (('.075','.1','.8','.9'),13,1)]:
        c=tuple(map(Q,r))
        x,y,a,b=c
        q={k:v for k,v in p.items() if x-Q(1,20)<=k[0]<=y+Q(1,20)
           and a-Q(1,20)<=k[1]<=b+Q(1,20) and (3-k[0]**2)*k[0]**2*k[1]<=1-3*k[0]**2}
        assert len(q)==m and all(v<B for v in q.values())
        assert passes(c,q,INTERIOR,16)==(n,None)
        print('west',r,m,n,flush=True)

def region(p):
    from inverse_clip_cells import score,cell_lower,corners,included,tiles,WIDTH
    assert fingerprint(p)=='0c8d71ee2d2205571a71ff503e71b484410d150ae432f722466baab12c4ea985'
    rect=[(WIDTH,Q(17,40),Q('.9'),Q(1)),(WIDTH,Q('.1'),Q('.8'),Q(1))]
    cells=[c for c in sorted(tiles()) if c[1]>WIDTH and not included(c,rect)]
    assert len(cells)==len(set(cells))==828 and LEVEL<INTERIOR<S
    assert {k for c in cells for k in corners(c)}==set(p)
    p={k:Q(v*UNIT//1,UNIT) for k,v in p.items()}
    west(p)
    left=[c for c in cells if cell_lower(c,p)<INTERIOR and score(c,p)<INTERIOR]
    assert len(left)==9
    for c in left:
        x,y,a,b=c
        q={k:v for k,v in p.items() if x-Q(1,20)<=k[0]<=y+Q(1,20)
           and a-Q(1,20)<=k[1]<=b+Q(1,20) and (3-k[0]**2)*k[0]**2*k[1]<=1-3*k[0]**2}
        assert all(v<B for v in q.values())
        assert passes(c,q,INTERIOR,12)==(1,None)
        print('interior contact',tuple(map(str,c)),len(q),flush=True)
    print('interior passes',INTERIOR,flush=True)

if __name__=='__main__':
    assert __debug__
    exterior()
    region(finish(inside(base())))
    print('conditional comparison',LEVEL)
