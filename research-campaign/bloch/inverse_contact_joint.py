"""OpenAI Codex. Combine a shifted auxiliary direction with a reflected sample."""
from inverse_contact_transfer import (Q,cap,B,north,pair,exterior,transfer,
    region,finish,inside,base,INTERIOR,S,Path,json,UNIT,lower,symmetric)
from inverse_contact_wider import A,H,T,cot,gap,cover,CAP,SUPPORT,D,U
from inverse_edge_focus import point

FILE=Path(__file__).with_suffix('.json')
TARGET=Q('.452745')

def joint(p):
    assert __debug__ and len(p)==28 and TARGET<INTERIOR<S<B
    (angle,row),second=json.loads(FILE.read_text())
    p=p.copy()
    for record in row,second:
        assert len(dict(record[1]))==len(record[1])
        assert all(0<=i<426+len(record[2]) for i,w in record[1])
    k=tuple(map(Q,row[0]))
    assert k==(Q(7,20),Q(39,40)) and len(row[2])==106
    assert Q(angle)==Q(34625843,10**8)
    v=point(row,S,Q(angle))*UNIT//1
    assert v==452868638683 and p[k]<Q(v,UNIT)<B
    p[k]=Q(v,UNIT)
    k=tuple(map(Q,second[0]))
    assert k==(Q(83,200),symmetric(Q(83,200))[0]) and 0<k[1]<1
    v=lower(second)*UNIT//1
    assert v==452766574977 and len(second[2])==56 and k not in p
    p[k]=Q(v,UNIT)
    return p

def east(p):
    assert CAP+Q(SUPPORT[-1],D)*(TARGET-U)>TARGET
    assert max(abs(cot(A,T)),abs(cot(H,1)))+gap(H,T)<Q('.331')
    cap()
    p=joint(transfer(p))
    assert cover(p,TARGET)==(46,24,None)
    print('joint eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    east(north(pair(exterior())))
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
