"""OpenAI Codex. Five additional refinements of the symmetric price."""
from inverse_contact_integral import (Q,cap,cover,B,north,pair,exterior,
    region,finish,inside,base,INTERIOR,S)
from inverse_contact_north import Path,json,UNIT,lower,symmetric

FILE=Path(__file__).with_suffix('.json')
TARGET=Q('.4527286')

def refine(p):
    assert __debug__ and len(p)==28 and TARGET<INTERIOR<S<B
    x=Q(52,125)
    row=json.loads(FILE.read_text())
    k=tuple(map(Q,row[0]))
    assert k==(x,symmetric(x)[0]) and len(row[2])==59
    assert len(dict(row[1]))==len(row[1])
    assert all(0<=i<426+len(row[2]) for i,w in row[1])
    v=lower(row)*UNIT//1
    assert v==452764992585 and p[k]<Q(v,UNIT)<B
    p=p.copy()
    p[k]=Q(v,UNIT)
    return p

def east(p):
    cap()
    p=refine(p)
    assert cover(p,TARGET)==(61,32,None)
    print('refined eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
