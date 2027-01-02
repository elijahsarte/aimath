"""Exact coordinate reweighting of the largest active rows at weak endpoints."""
import argparse
from fractions import Fraction as Q

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from hybrid import hybrid, THRESHOLD
from section_dual_rescale import candidate as scaled_candidate


def row_score(row,target):
    return hybrid(row)+(target-THRESHOLD)*sum(map(Q,row['lambda']))


def replace_weight(row,index,new_weight):
    out=dict(row)
    out['dual']=[[int(i),str(new_weight if int(i)==index else Q(w))]
                 for i,w in row['dual']]
    assert len({i for i,_ in out['dual']})==len(out['dual'])
    assert all(Q(w)>=0 for _,w in out['dual'])
    assert out.get('extra',[])==row.get('extra',[])
    return out


def run(row_count=8,pass_count=2):
    target,_=WITNESS
    plain,conditional=records()
    problems=[((Q(81,16000),Q(99999,100000)),
               (Q(33,4000),Q(99999,100000)),Q(193,200)),
              ((Q(1,1000),Q(99999,100000)),
               (Q(1,1000),Q(1,2)),Q(99,100))]
    factors=tuple(map(Q,('1/2','3/4','9/10','19/20','1','21/20','11/10','5/4','3/2')))
    for key,donor,scale in problems:
        source=conditional[donor]
        baseline=reprice(key,point_lower52(plain[key],R) if key in plain else Q(-1),
                         conditional.get(key),target,STRIP_START)
        lam=tuple(map(Q,source['lambda']))
        current=scaled_candidate(source,key,scale,lam)
        initial=row_score(current,target)
        selected=sorted(current['dual'],key=lambda x:Q(x[1]),reverse=True)[:row_count]
        passes=[]
        for _ in range(pass_count):
            updates=0
            for index,_ in selected:
                index=int(index)
                old=next(Q(w) for i,w in current['dual'] if int(i)==index)
                best=(row_score(current,target),old)
                for factor in factors:
                    trial=replace_weight(current,index,old*factor)
                    value=row_score(trial,target)
                    if value>best[0]:best=(value,old*factor)
                if best[1]!=old:
                    current=replace_weight(current,index,best[1])
                    updates+=1
            passes.append(updates)
        result=row_score(current,target)
        assert initial<result<baseline and result<target
        print('Endpoint',tuple(map(str,key)),'donor',tuple(map(str,donor)),
              'active rows searched',len(selected),'coordinate updates',passes,flush=True)
        print('Initial',float(initial),'result',float(result),
              'gain',float(result-initial),'exact gain positive',result>initial,
              'exact gain fraction',str(result-initial),
              'exact target deficit positive',target>result,
              'exact baseline deficit',baseline-result>0,flush=True)
        print('Top active weights after search',
              sorted(current['dual'],key=lambda x:Q(x[1]),reverse=True)[:8],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--rows',type=int,default=8)
    parser.add_argument('--passes',type=int,default=2)
    args=parser.parse_args()
    run(args.rows,args.passes)
