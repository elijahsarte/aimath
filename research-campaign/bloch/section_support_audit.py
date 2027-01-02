"""Inspect active support rows of stored conditional duals near v=1."""
import json
from fractions import Fraction as Q
from pathlib import Path

from angular_threshold import WITNESS
from bridge_cover import records
from hybrid import THRESHOLD, hybrid

NBASE=6*len(json.loads(Path('/workspaces/aimath/.build/projects/BlochsConstant/'
                            'radial_dual17.json').read_text())['rows'])+12


def support(record):
    extra=record.get('extra',[])
    return frozenset(('base',int(i)) if int(i)<NBASE else
                     ('extra',tuple(extra[int(i)-NBASE]))
                     for i,w in record['dual'] if Q(w)>0)


def run():
    target,_=WITNESS
    _,conditional=records()
    for key in ((Q(81,16000),Q(99999,100000)),
                (Q(1,1000),Q(99999,100000))):
        ranked=[]
        for donor,row in conditional.items():
            candidate=dict(row,t=str(key[0]),v=str(key[1]))
            value=hybrid(candidate)+(target-THRESHOLD)*sum(map(Q,row['lambda']))
            ranked.append((value,donor,row))
        ranked.sort(reverse=True,key=lambda x:x[0])
        top=ranked[:10]
        sets=[support(row) for _,_,row in top]
        common=set.intersection(*(set(s) for s in sets))
        union=set.union(*(set(s) for s in sets))
        print('Endpoint',tuple(map(str,key)),'conditional records',len(ranked),flush=True)
        print('Top-ten source support intersection/union',len(common),len(union),
              'mean active size',sum(map(len,sets))//len(sets),flush=True)
        for value,donor,row in ranked[:5]:
            print('candidate',tuple(map(str,donor)),'value',float(value),
                  'active',len(support(row)),'extra',len(row.get('extra',[])),
                  'lambda',tuple(map(str,row['lambda'])),flush=True)


if __name__=='__main__':
    run()
