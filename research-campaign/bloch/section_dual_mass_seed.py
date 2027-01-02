"""OpenAI Codex. Dual certificates initialized by exact cancellation of even terms."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from section_dual_joint_active import base, proposal

FILE = Path(__file__).with_suffix('.json')
UNIT = 10**18


def fixed(w):
    v = Q(w)*UNIT
    assert v.denominator == 1
    return int(v)


def generate(seed,key,target,exe):
    best = None
    for rho in (.82,.86,.90,.92,.95):
        dual,lam = proposal(seed,key,exe,rho,250)
        seed = dict(seed,dual=dual,**{'lambda':lam})
        score = base.replay_score(seed,target)
        print('rho',rho,'floor gap x 10^20', (target-score)*10**20//1,flush=True)
        if best is None or score > best[0]:
            best = score,dict(key=list(map(str,key)),rho=str(rho),
                rows=[[i,fixed(w)] for i,w in dual],multipliers=list(map(fixed,lam)),
                score_floor_20=score*10**20//1)
    return best[1]


def verify(row, key, data, target, price):
    assert data['key']==list(map(str,key))
    rows,lam = data['rows'],data['multipliers']
    assert len({i for i,_ in rows}) == len(rows)
    assert all(type(i) is int and (0 <= i < 414 or 426 <= i < 426+len(row['extra']))
               and type(w) is int and w > 0 for i,w in rows)
    assert len(lam)==3 and all(type(x) is int and x>=0 for x in lam)
    trial = dict(row,dual=[[i,str(Q(w,UNIT))] for i,w in rows],
                 **{'lambda':[str(Q(x,UNIT)) for x in lam]})
    score = base.replay_score(trial,target)
    assert score*10**20//1 == data['score_floor_20']
    print(data['key'],len(rows),'floor x 10^20 score, gain on price, target gap',
          [x*10**20//1 for x in (score,score-price,target-score)],flush=True)
    assert 0 < 70*(target-score) < target-price
    return trial


def run_all(tmp,output=None):
    assert __debug__
    if output is not None:
        exe = str(Path(tmp)/'hint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_joint_hint.cpp')),
             '-o',exe],check=True)
        witnesses = []
    else:
        witnesses = json.loads(FILE.read_text())
        assert len(witnesses)==len(base.CASES)
    target = base.WITNESS[0]
    plain,conditional = base.records()
    for idx,(key,donor,_) in enumerate(base.CASES):
        _,masses = base.j.triple(*key)
        seed = base.candidate(conditional[donor],key,Q(0),masses)
        seed['dual'] = []
        price = base.reprice(key,base.point_lower52(plain[key],base.R)
                              if key in plain else Q(-1),conditional.get(key),
                              target,base.STRIP_START)
        assert base.replay_score(seed,target)<price<target
        if output is not None:
            witnesses.append(generate(seed,key,target,exe))
        verify(seed,key,witnesses[idx],target,price)
    if output is not None:
        with output.open('x') as f:
            json.dump(witnesses,f,separators=(',',':'))
            f.write('\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--generate',type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run_all(tmp,args.generate)
