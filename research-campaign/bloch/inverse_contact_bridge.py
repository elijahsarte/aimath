"""OpenAI Codex. Insert a new symmetric contact between 0.415 and 0.416."""
from inverse_contact_refine import (Q,cap,cover,B,north,pair,exterior,refine,
    region,finish,inside,base,INTERIOR,S,Path,json,UNIT,lower,symmetric)

FILE=Path(__file__).with_suffix('.json')
TARGET=Q('.452732')

def bridge(p):
    assert __debug__ and len(p)==28 and TARGET<INTERIOR<S<B
    x=Q(1663,4000)
    row=json.loads(FILE.read_text())
    k=tuple(map(Q,row[0]))
    assert k==(x,symmetric(x)[0]) and 0<k[1]<1 and len(row[2])==58
    assert len(dict(row[1]))==len(row[1])
    assert all(0<=i<426+len(row[2]) for i,w in row[1])
    v=lower(row)*UNIT//1
    assert v==452784770876 and k not in p and Q(v,UNIT)<B
    p=p.copy()
    p[k]=Q(v,UNIT)
    return p

def east(p):
    cap()
    p=bridge(refine(p))
    assert cover(p,TARGET)==(84,32,None)
    print('bridge eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
