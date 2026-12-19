"""OpenAI Codex. Reprice the non-symmetric direction at 7/20."""
from inverse_contact_transfer import (Q,cap,B,north,pair,exterior,transfer,
    region,finish,inside,base,INTERIOR,S,Path,json,UNIT)
from inverse_contact_wider import A,H,T,cot,gap,cover,CAP,SUPPORT,D,U
from inverse_edge_focus import point

FILE=Path(__file__).with_suffix('.json')
TARGET=Q('.452744')

def flank(p):
    assert __debug__ and len(p)==28 and TARGET<INTERIOR<S<B
    angle,row=json.loads(FILE.read_text())
    k=tuple(map(Q,row[0]))
    assert k==(Q(7,20),Q(39,40)) and len(row[2])==111
    assert Q(angle)==Q(34629843,10**8)
    assert len(dict(row[1]))==len(row[1])
    assert all(0<=i<426+len(row[2]) for i,w in row[1])
    v=point(row,S,Q(angle))*UNIT//1
    assert v==452866829459 and p[k]<Q(v,UNIT)<B
    p=p.copy()
    p[k]=Q(v,UNIT)
    return p

def east(p):
    assert CAP+Q(SUPPORT[-1],D)*(TARGET-U)>TARGET
    assert max(abs(cot(A,T)),abs(cot(H,1)))+gap(H,T)<Q('.331')
    cap()
    p=flank(transfer(p))
    assert cover(p,TARGET)==(46,21,None)
    print('flank eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
