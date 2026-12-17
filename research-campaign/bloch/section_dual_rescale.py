"""Exact local rescaling of active conditional dual supports at weak endpoints."""
import argparse
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from hybrid import THRESHOLD, hybrid


def candidate(row,key,scale,lambdas):
    assert scale >= 0 and all(Q(w)>=0 for _,w in row['dual'])
    assert all(x>=0 for x in lambdas)
    assert len({int(i) for i,_ in row['dual']})==len(row['dual'])
    out=dict(row,t=str(key[0]),v=str(key[1]))
    out['dual']=[[int(i),str(Q(w)*scale)] for i,w in row['dual']]
    out['lambda']=[str(x) for x in lambdas]
    assert out.get('extra',[])==row.get('extra',[])
    assert [i for i,_ in out['dual']]==[int(i) for i,_ in row['dual']]
    return out


def score(row,target):
    return hybrid(row)+(target-THRESHOLD)*sum(map(Q,row['lambda']))


def run(verify_known=False):
    target,_=WITNESS
    plain,conditional=records()
    problems=[((Q(81,16000),Q(99999,100000)),
               (Q(33,4000),Q(99999,100000)),(0,2)),
              ((Q(1,1000),Q(99999,100000)),
               (Q(1,1000),Q(1,2)),(2,))]
    known_scales=(Q(193,200),Q(99,100))
    for problem_index,(key,donor,active_lam) in enumerate(problems):
        source=conditional[donor]
        lam0=tuple(map(Q,source['lambda']))
        baseline=reprice(key,point_lower52(plain[key],R) if key in plain else Q(-1),
                         conditional.get(key),target,STRIP_START)
        original=candidate(source,key,Q(1),lam0)
        base_score=score(original,target)
        best=(base_score,Q(1),lam0)
        # Search a rational scale of every active row multiplier.
        if verify_known:
            s=known_scales[problem_index]
            best=(score(candidate(source,key,s,lam0),target),s,lam0)
        else:
            for n in range(800,1201,5):
                s=Q(n,1000)
                value=score(candidate(source,key,s,lam0),target)
                if value>best[0]:best=(value,s,lam0)
        row_scale=best[1]
        best_lam=(best[0],best[2])
        if verify_known:
            best_lam=(best[0],lam0)
        elif active_lam==(0,2):
            # Reoptimize the two positive endpoint multipliers while keeping
            # the zero middle multiplier at its active constraint.
            for x in range(0,101,5):
                for z in range(800,1201,10):
                    trial=(Q(x,1000),Q(0),Q(z,1000))
                    value=score(candidate(source,key,row_scale,trial),target)
                    if value>best_lam[0]:best_lam=(value,trial)
        elif not verify_known:
            for z in range(800,1201,5):
                trial=(Q(0),Q(0),Q(z,1000))
                value=score(candidate(source,key,row_scale,trial),target)
                if value>best_lam[0]:best_lam=(value,trial)
        # Revisit the row scale at the best lambda vector.
        best=(best_lam[0],row_scale,best_lam[1])
        if not verify_known:
            for n in range(800,1201,5):
                s=Q(n,1000)
                value=score(candidate(source,key,s,best[2]),target)
                if value>best[0]:best=(value,s,best[2])
        replay=score(candidate(source,key,best[1],best[2]),target)
        assert (replay==best[0] and base_score<best[0]<baseline and
                best[0]<target)
        print('Endpoint',tuple(map(str,key)),'donor',tuple(map(str,donor)),
              'active rows',len(source['dual']),'active extras',len(source.get('extra',[])),
              'original',float(base_score),'existing endpoint bound',float(baseline),flush=True)
        print('Best local exact score',float(best[0]),'margin to target',
              float(best[0]-target),'exact pass',best[0]>=target,
              'row scale',str(best[1]),'lambda',tuple(map(str,best[2])),flush=True)
        print('Gain over unmodified transplanted support',
              float(best[0]-base_score),'exact strict gain',best[0]>base_score,
              'exact gain fraction',str(best[0]-base_score),flush=True)
        print('Exact target deficit fraction',str(target-best[0]),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--verify-known',action='store_true')
    run(parser.parse_args().verify_known)
