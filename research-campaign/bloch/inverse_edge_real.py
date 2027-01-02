"""OpenAI Codex. Project diagonal pairs to the real coefficient subspace."""
from inverse_edge_pair import Q,s,source,GRID,UNIT,objective,geometry,THRESHOLD,pieces
from inverse_edge_weighted import combined,prepare
from inverse_stationary import row_feature,boxes
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json

FILE=Path(__file__).with_suffix('.json')
LEVEL=Q('.45209')

def base(j):
    rows,extra,grid=source()
    (q,t),ids=grid[GRID[j]]
    assert len(set(ids))==1
    i=ids[0]
    u,_=s.geometry(i)
    v,_=geometry(q,t)
    assert u==v or v==(-u[0],u[1])
    lam,b,ws,x=rows[str(i)]
    return i,lam,ws,extra+x


def lower(j,record,target=LEVEL):
    assert __debug__
    i,_,_,extra=base(j)
    a,weights,added=record
    assert type(a) is int and a>=0
    lam=Q(a,UNIT)
    res,const=objective(i)
    D,R=s.D,s.R
    cost=s.ceil(lam*(target-R+s.primitive_tail(R))*D)
    for k in range(2,s.j.N+1,2):
        x,y,d=s.triple_int((lam*R**(k+1)/(k+1),0))
        s.add_product(res,k-2,D,0,x,y,d)
    assert len(weights)==len(dict(weights))
    total=1+lam
    atoms,_=s.j.triple(Q(0),Q(0))
    for idx,w in weights:
        assert type(idx) is type(w) is int and w>0
        w=Q(w,UNIT)
        kind,z,eta,c=s.selected_row(idx,atoms,extra+added)
        total+=w
        cost+=s.ceil(c*w*D)
        if kind=='a2':
            b,c,d=s.triple_int(s.j.scale(z,w))
            s.add_product(res,0,D,0,b,c,d)
        else:
            b,c,d=s.triple_int(s.j.scale(eta,w))
            for k,(x,y) in enumerate(s.powers(z),2):
                s.add_product(res,k-2,x,y,b,c,d)
    radius=s.ceil(total)
    err=s.penalty([abs(x)+1+2*(2*k*radius+len(weights)+5)
                   for k,(x,y) in enumerate(res,2)])
    return const-Q(cost,D)-s.primitive_tail(s.Q0)-err


def propose(j,exe,target=LEVEL):
    i,lam,ws,extra=base(j)
    res,_=objective(i)
    atoms,_=s.j.triple(Q(0),Q(0))
    keys={}
    for k in [i for i,w in ws]+list(range(426+len(extra))):
        keys.setdefault(s.selected_row(k,atoms,extra),k)
    active=dict(ws)
    data=[f'{len(keys)+1} {len(res)} 200 .95']
    data.extend(f'{x*100/s.D} 0 {float(b)}' for (x,y),b in zip(res,boxes(),strict=True))
    for k in keys.values():
        feature,cost=row_feature(k,atoms,extra)
        data.append(f'0 {active.get(k,0)*100/UNIT} {float(cost)}')
        data.extend(f'{x/s.D} 0' for x,y in feature)
    R=s.R
    data.append(f'0 {lam*100/UNIT} {float(target-R+s.primitive_tail(R))}')
    for k in range(2,s.j.N+1):
        a=R**(k+1)/(k+1) if k%2==0 else 0
        data.append(f'{float(a)} 0')
    ans=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    w=list(map(int,ans.stdout.split()))
    assert len(w)==len(keys)+1 and min(w)>=0
    return [w[-1],[[k,v] for k,v in zip(keys.values(),w[:-1],strict=True) if v],[]]


def generate():
    result={}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for u in [269,272,124,127,267,123]:
            j=GRID.index(u)
            r=propose(j,exe)
            a,b=combined(j,j,1,1)
            old=(a-b*(LEVEL-THRESHOLD))/2
            print(u,base(j)[0],float(old),float(lower(j,r)),flush=True)
            result[str(u)]=r
    return result


def diagonal(target=LEVEL):
    data=json.loads(FILE.read_text())
    out={}
    for u,record in data.items():
        j=GRID.index(int(u))
        idx=base(j)[0]
        assert idx not in out
        out[idx]=lower(j,record,target)
    return {j:out[base(j)[0]] for j in range(len(GRID)) if len(set(source()[2][GRID[j]][1]))==1 and base(j)[0] in out}


OFFSET=Q('.0160886301')


def check():
    from inverse_edge_weighted import table
    p,l=prepare()
    d=diagonal()
    assert len(d)==11 and min(d.values())>Q('.4582')
    results=table(p,l,LEVEL,OFFSET,diagonal=d)
    assert len(results)==10 and all(results.values()) and sum(results.values())==32
    print('shifted real',LEVEL,'offset',OFFSET,'arc pairs',results,flush=True)


if __name__=='__main__':
    check()
