"""Search exact convex mixtures of stored conditional duals near v=1."""
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from hybrid import hybrid, THRESHOLD

BUILD = Path('/workspaces/aimath/.build/projects/BlochsConstant')
NBASE = 6*len(json.loads((BUILD/'radial_dual17.json').read_text())['rows'])+12


def transplanted(row, key):
    return dict(row, t=str(key[0]), v=str(key[1]))


def conditional_value(row,target):
    lam=sum(map(Q,row['lambda']))
    return hybrid(row)+(target-THRESHOLD)*lam


def mix(records_, weights, key):
    extra_rows = []
    extra_ids = {}
    dual = {}
    lam = [Q(0)]*3
    for record, factor in zip(records_,weights,strict=True):
        for j,ws in enumerate(record['lambda']):
            lam[j] += factor*Q(ws)
        source_extra = record.get('extra',[])
        for index,ws in record['dual']:
            index = int(index)
            if index >= NBASE:
                row = tuple(source_extra[index-NBASE])
                if row not in extra_ids:
                    extra_ids[row] = len(extra_rows)
                    extra_rows.append(list(row))
                index = NBASE+extra_ids[row]
            dual[index] = dual.get(index,Q(0))+factor*Q(ws)
    return {
        't':str(key[0]), 'v':str(key[1]), 'extra':extra_rows,
        'dual':[[i,str(w)] for i,w in sorted(dual.items()) if w],
        'witness':'0','halfwidth':'0','lambda':[str(x) for x in lam],
    }


def run():
    target,_=WITNESS
    plain,conditional=records()
    keys=[(Q(81,16000),Q(99999,100000)),(Q(1,1000),Q(99999,100000))]
    for key in keys:
        base=reprice(key,point_lower52(plain[key],R) if key in plain else Q(-1),
                     conditional.get(key),target,STRIP_START)
        pool=[]
        for donor,record in conditional.items():
            candidate=transplanted(record,key)
            value=conditional_value(candidate,target)
            pool.append((value,record))
        pool.sort(reverse=True,key=lambda x:x[0])
        print('Endpoint',tuple(map(str,key)),'existing bound',float(base),
              'single dual best',float(pool[0][0]),flush=True)
        tops=[r for _,r in pool[:12]]
        best_pair=(Q(-1),None,None)
        for x,y in combinations(tops,2):
            candidate=mix((x,y),(Q(1,2),Q(1,2)),key)
            value=conditional_value(candidate,target)
            if value>best_pair[0]:best_pair=(value,x,y)
        print('Best pair average',float(best_pair[0]),'exact',str(best_pair[0]),
              'margin',float(best_pair[0]-target),flush=True)
        best_triple=Q(-1)
        for x,y,z in combinations(tops,3):
            candidate=mix((x,y,z),(Q(1,3),)*3,key)
            value=conditional_value(candidate,target)
            if value>best_triple:best_triple=value
        print('Best triple average',float(best_triple),'exact',str(best_triple),
              'margin',float(best_triple-target),flush=True)
        best_grid=(Q(-1),None)
        for x,y in combinations(tops[:8],2):
            for n in range(1,10):
                candidate=mix((x,y),(Q(n,10),Q(10-n,10)),key)
                value=conditional_value(candidate,target)
                if value>best_grid[0]:best_grid=(value,(x,y,n))
        print('Best tenths pair',float(best_grid[0]),'exact',str(best_grid[0]),
              'margin',float(best_grid[0]-target),flush=True)


if __name__=='__main__':
    run()
