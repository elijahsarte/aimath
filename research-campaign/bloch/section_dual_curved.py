"""OpenAI Codex. Joint curvature hints followed by exact rational score replay."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from section_dual_mass_seed import FILE, base, verify
from section_dual_joint_active import D, selected_row, powers, primitive_tail, boxes

def proposal(row,key,seed,exe,rho,rounds):
    atoms,p=base.j.triple(*key)
    extra=row['extra']
    active={int(i):Q(w) for i,w in seed['dual']}
    tags={}
    for i in list(active)+list(range(426+len(extra))):
        tag=selected_row(i,atoms,extra)
        if tag[0]=='sample':tags.setdefault(tag,i)
    residual=base.residual(row)
    data=[f'{len(tags)+3} {len(residual)} {rounds} {rho}']
    for (x,y),bound in zip(residual,boxes(),strict=True):
        data.append(f'{x*10**9/D} {y*10**9/D} {float(bound)}')
    for i in tags.values():
        feature,cost=base.row_feature(i,atoms,extra)
        data.append(f'0 {float(active.get(i,0)*10**9)} {float(cost)}')
        data.extend(f'{x/D} {y/D}' for x,y in feature)
    for atom,mass,lam in zip(atoms,p,seed['lambda']):
        data.append(f'{float(mass*10**9)} {float((Q(lam)-mass)*10**9)} {float(base.R-base.WITNESS[0]+primitive_tail(base.R))}')
        for k,(x,y) in enumerate(powers(base.j.scale(atom,base.R)),2):
            factor=-base.R/(k+1) if k%2==0 else Q(0)
            data.append(f'{float(x*factor/D)} {float(y*factor/D)}')
    output=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    weights=list(map(int,output.stdout.split()))
    assert len(weights)==len(tags)+3 and min(weights[:-3])>=0
    return dict(row,dual=[[i,str(Q(w,10**21))] for i,w in zip(tags.values(),weights) if w],
              **{'lambda':[str(max(Q(0),m+Q(w,10**21))) for m,w in zip(p,weights[-3:])]})

WITNESS=Path(__file__).with_suffix('.json')
UNIT=10**21


def fixed(x):
    t=Q(x)*UNIT
    assert t.denominator==1
    return int(t)


def generate(row,key,seed,exe,target):
    best=None
    masses=base.j.triple(*key)[1]
    for rho in (.92,.90):
        seed=proposal(row,key,seed,exe,rho,150)
        score=base.replay_score(seed,target)
        if best is None or score>best[0]:
            best=score,dict(key=list(map(str,key)),rho=str(rho),
                rows=[[i,fixed(w)] for i,w in seed['dual']],
                delta=[fixed(Q(x)-y) for x,y in zip(seed['lambda'],masses,strict=True)],
                score_floor_20=score*10**20//1)
    return best[1]


def replay(row,key,data,initial,price,target):
    assert data['key']==list(map(str,key))
    rows,delta=data['rows'],data['delta']
    assert len({i for i,_ in rows})==len(rows)
    assert all(type(i) is int and (0<=i<414 or 426<=i<426+len(row['extra']))
               and type(w) is int and w>0 for i,w in rows)
    assert len(delta)==3 and all(type(d) is int for d in delta)
    masses=base.j.triple(*key)[1]
    lam=[m+Q(d,UNIT) for m,d in zip(masses,delta,strict=True)]
    assert min(lam)>=0
    trial=dict(row,dual=[[i,str(Q(w,UNIT))] for i,w in rows],**{'lambda':list(map(str,lam))})
    score=base.replay_score(trial,target)
    assert score*10**20//1==data['score_floor_20']
    print(data['key'],len(rows),'floor x 10^20 score, gain on seed, target gap',
          [x*10**20//1 for x in (score,score-initial,target-score)],flush=True)
    assert 0 < 150*(target-score) < target-price and score>initial
    return trial


def check(tmp,output=None):
    assert __debug__
    if output is not None:
        exe=str(Path(tmp)/'curve')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        witnesses=[]
    else:
        witnesses=json.loads(WITNESS.read_text())
        assert len(witnesses)==len(base.CASES)
    plain,conditional=base.records()
    target=base.WITNESS[0]
    for idx,((key,donor,_),data) in enumerate(zip(base.CASES,json.loads(FILE.read_text()),strict=True)):
        row=base.candidate(conditional[donor],key,Q(0),base.j.triple(*key)[1])
        row['dual']=[]
        price=base.reprice(key,base.point_lower52(plain[key],base.R) if key in plain else Q(-1),
                           conditional.get(key),target,base.STRIP_START)
        seed=verify(row,key,data,target,price)
        if output is not None:
            witnesses.append(generate(row,key,seed,exe,target))
        yield key,replay(row,key,witnesses[idx],base.replay_score(seed,target),price,target)
    if output is not None:
        with output.open('x') as f:
            json.dump(witnesses,f,separators=(',',':'))
            f.write('\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--generate',type=Path)
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        list(check(tmp,args.generate))
