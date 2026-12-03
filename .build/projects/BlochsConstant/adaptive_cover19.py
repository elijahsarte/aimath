"""Build a joint-measure angular cover with exact bounds and adaptive bisection.
LP search uses SciPy/NumPy, not trusted. Completed cover is separate from bundled data.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse,json,heapq
import joint18 as j
from fast_dual19 import point_lower
from joint_cover19 import curvature
ROOT=Path(__file__).resolve().parent
TARGET=Q(448503,10**6)

def cell_bound(cell,points):
    a,b,c,d=cell
    assert 0<=a<b<=Q(3,5) and 0<=c<d<=1
    H,K=curvature(b)
    return min(points[x,y] for x in (a,b) for y in (c,d))-(H*(b-a)**2+K*(d-c)**2)/8

def corners(cell):
    a,b,c,d=cell
    return [(a,c),(a,d),(b,c),(b,d)]

def split(cell):
    a,b,c,d=cell;H,K=curvature(b)
    if H*(b-a)**2>=K*(d-c)**2:
        m=(a+b)/2;return (a,m,c,d),(m,b,c,d)
    m=(c+d)/2;return (a,b,c,m),(a,b,m,d)

def initial_cells():
    T=[Q(i,20) for i in range(13)];V=[Q(i,10) for i in range(11)]
    return [(a,b,c,d) for a,b in zip(T,T[1:]) for c,d in zip(V,V[1:])]

def search(seed,output,budget=250,rounds=0):
    if budget<0 or rounds<0:raise ValueError("Budget and rounds must be nonnegative")
    # Never accept a claimed bound from a checkpoint; recompute all duals.
    data=json.loads(Path(seed).read_text()); records={};points={}
    for r in data.get('records',data.get('points',[])):
        key=Q(r['t']),Q(r['v']); val=point_lower(r)
        if key not in points or val>points[key]:points[key]=val;records[key]=r
    added=0;queue=[];good=[];pending=[];serial=0;refined=set()
    def ensure(key):
        nonlocal added
        if key in points and (rounds==0 or points[key]>=TARGET or key in refined):return True
        if added>=budget:return key in points
        t,v=key;_,dual,extra=j.discover(t,v,rounds)
        r={'t':str(t),'v':str(v),'dual':dual,'extra':extra,'witness':'0','halfwidth':'0'}
        val=point_lower(r);refined.add(key)
        if key not in points or val>points[key]:points[key]=val;records[key]=r
        added+=1
        return True
    def enqueue(cell):
        nonlocal serial
        if not all(ensure(key) for key in corners(cell)):
            pending.append(cell);return
        L=cell_bound(cell,points)
        if L>=TARGET:good.append(cell);return
        a,b,c,d=cell;slack=min(points[k] for k in corners(cell))-TARGET
        # First refine those already above target at all corners. Retain
        # every uncovered leaf; do not silently discard an unsuccessful cell.
        priority=(slack<=0,-(b-a)*(d-c),-slack,serial)
        serial+=1;heapq.heappush(queue,(priority,cell))
    if "cells" in data and "uncovered" in data:
        from wide_cover19 import parse_cells, partition
        old_good=parse_cells(data["cells"]);old_pending=parse_cells(data["uncovered"])
        partition(old_good,old_pending)
        for cell in old_good:
            if not all(k in points for k in corners(cell)) or cell_bound(cell,points)<TARGET:
                raise ValueError("Previously certified cell fails fresh verification")
            good.append(cell)
        for cell in old_pending:enqueue(cell)
    else:
        for cell in initial_cells():enqueue(cell)
    splits=0
    while queue and added<budget:
        _,cell=heapq.heappop(queue);a,b,c,d=cell
        if min(b-a,d-c)<Q(1,100000):pending.append(cell);continue
        # Points that fail can be revisited in a stronger adaptive-cut run.
        if min(points[k] for k in corners(cell))<TARGET:
            pending.append(cell);continue
        for child in split(cell):enqueue(child)
        splits+=1
        if splits%20==0:print('splits',splits,'new points',added,'certified cells',len(good),flush=True)
    pending.extend(cell for _,cell in queue)
    from wide_cover19 import partition
    partition(good,pending)
    assert all(cell_bound(c,points)>=TARGET for c in good)
    result={'target':str(TARGET),'records':[records[k] for k in sorted(records)],'cells':[[str(x) for x in cell] for cell in sorted(good)],'uncovered':[[str(x) for x in cell] for cell in sorted(pending)],'new_points':added,'total_checked_points':len(points)}
    Path(output).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('certified cells',len(good),'covered area',float(sum((b-a)*(d-c) for a,b,c,d in good)),'uncovered cells',len(pending),'points',len(points),flush=True)
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--seed',default=str(ROOT/'joint_wide19.json'));p.add_argument('--output',default=str(ROOT/'joint_cover19_discovered.json'));p.add_argument('--budget',type=int,default=250);p.add_argument('--rounds',type=int,default=0);a=p.parse_args();search(a.seed,a.output,a.budget,a.rounds)
