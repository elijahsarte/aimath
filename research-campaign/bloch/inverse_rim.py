"""OpenAI Codex. Proposal of angular prices on the upper-right rim."""
from inverse_stationary_gate import UNIT, Q, TemporaryDirectory, Path, run, read, s
from inverse_stationary_cover import records, STRIP_START, point_lower52, R, interval_lower, envelope
from section_dual_residual_guided import row_feature, residual
from ellipsoid50 import boxes
from hybrid import hybrid, THRESHOLD
import json

LEVEL=Q('.448705')


def score(row,target=LEVEL):
    return hybrid(row)+(target-THRESHOLD)*sum(map(Q,row['lambda']))


def hint(key,seed,exe,extra,target=LEVEL,rho=.95,rounds=200):
    atoms,mass=s.j.triple(*key)
    active={int(i):Q(w) for i,w in seed['dual']}
    keys={}
    for i in list(active)+list(range(426+len(extra))):
        tag=s.selected_row(i,atoms,extra)
        keys.setdefault(tag,i)
    t,v=key
    base=dict(t=str(t),v=str(v),extra=extra,dual=[],**{'lambda':['0']*3})
    res=residual(base)
    data=[f'{len(keys)+3} {len(res)} {rounds} {rho}']
    scale=100
    for (x,y),bound in zip(res,boxes(),strict=True):
        data.append(f'{x*scale/s.D} {y*scale/s.D} {float(bound)}')
    for i in keys.values():
        feature,cost=row_feature(i,atoms,extra)
        data.append(f'0 {float(active.get(i,0)*scale)} {float(cost)}')
        data.extend(f'{x/s.D} {y/s.D}' for x,y in feature)
    for atom,lam in zip(atoms,seed.get('lambda',[0]*3),strict=True):
        data.append(f'0 {float(Q(lam)*scale)} {float(R-target+s.primitive_tail(R))}')
        for k,(x,y) in enumerate(s.powers(s.j.scale(atom,R)),2):
            f=-R/(k+1) if k%2==0 else Q(0)
            data.append(f'{float(x*f/s.D)} {float(y*f/s.D)}')
    result=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    weights=[Q(int(x),UNIT) for x in result.stdout.split()]
    assert len(weights)==len(keys)+3 and min(weights)>=0
    return dict(base,dual=[[i,str(w)] for i,w in zip(keys.values(),weights[:-3]) if w],
                **{'lambda':list(map(str,weights[-3:]))})


XS=Q(31,80),Q(2,5)
V=Q(19,20)
FILE=Path(__file__).with_suffix('.json')


def generate():
    plain,_=records()
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'curve')
        run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        out=[]
        for x in XS:
            source=plain[x,V]
            assert not source.get('extra')
            row=hint((x,V),source,exe,[])
            assert not any(map(Q,row['lambda']))
            out.append([[i,int(Q(w)*UNIT)] for i,w in row['dual']])
        with FILE.open('x') as stream:
            json.dump(out,stream,separators=(',',':'))
            stream.write('\n')


def rim():
    assert __debug__ and R==Q('.59') and V<STRIP_START<1
    trial=json.loads(FILE.read_text())
    values=[]
    for x,dual in zip(XS,trial,strict=True):
        assert all(type(i) is int and type(w) is int and w>0 for i,w in dual)
        row=dict(t=str(x),v=str(V),dual=[[i,str(Q(w,UNIT))] for i,w in dual])
        values.append(point_lower52(row,R))
    a,b=XS
    base=interval_lower(*values,envelope((a,b,V,V),0),b-a)
    cap=envelope((a,b,V,Q(1)),1)
    limit=Q('.44916')
    assert interval_lower(base,limit,cap,1-V)==limit and base-cap*(1-V)**2/2>=limit
    print('rim passed',limit,flush=True)


def certify(target=LEVEL):
    from inverse_stationary_cover import band,WIDTH,LEVEL as BAND,strip,tiles,in_strip,replay
    assert __debug__ and target<=min(Q('.44916'),BAND)
    band()
    rim()
    residual=strip(target)
    assert all(XS[0]<=a<b<=XS[-1] for a,b in residual)
    cells=sorted(tiles())
    interior=[c for c in cells if not in_strip(c)]
    focus=[c for c in interior if c[1]>WIDTH]
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162 and len(focus)==904
    assert not replay(0,32,target,focus,target=target)
    print('angular passed',target,flush=True)


if __name__=='__main__':
    certify()
