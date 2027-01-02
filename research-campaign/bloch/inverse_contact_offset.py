"""OpenAI Codex. Reprice a nonsymmetric sample by exchanging derivative supports."""
from inverse_contact_five import Q,S,UNIT,INTERIOR,EAST,B,Path,json,passes,exterior,region,finish,inside,base
from inverse_edge_focus import point

FILE=Path(__file__).with_suffix('.json')
LEVEL=Q('.452674')

def offset(p):
    assert __debug__ and LEVEL<INTERIOR<S<B and len(p)==26
    h,row=json.loads(FILE.read_text())
    k=tuple(map(Q,row[0]))
    assert k==(Q(2,5),Q(19,20)) and Q(h)==Q(19527471,50000000)
    assert len(dict(row[1]))==len(row[1]) and len(row[2])==92
    assert all(0<=i<426+len(row[2]) for i,w in row[1])
    assert row[3][1:]==[0,0]
    floor=point(row,S,Q(h))*UNIT//1
    assert floor==452705932162 and p[k]<Q(floor,UNIT)<B
    p=p.copy()
    p[k]=Q(floor,UNIT)
    assert passes(EAST,p,LEVEL,28)==(59,None)
    print('offset eastern bound',floor,LEVEL,flush=True)
    return p

if __name__=='__main__':
    assert __debug__
    offset(exterior())
    region(finish(inside(base())))
    print('conditional comparison',LEVEL)
