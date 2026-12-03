"""Resumable parallel angular search, restricted to shortest-gap representatives.
Discovery uses global NumPy/SciPy. Exact integer/rational checks control acceptance.
No discovery output automatically changes the Lean theorem or global report.
"""
import argparse,json,os,tempfile
from pathlib import Path
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
from adaptive_cover19 import corners,split,TARGET
from angular20 import cell_lower,redundant
from wide_cover19 import parse_cells,partition,area
from fast_dual21 import point_lower
from cover21 import moment_cell as old_moment_cell, classify_moments, moment_bounds
from envelope22 import M

def moment_cell(c):
    return old_moment_cell(c) or moment_bounds(c)[1] <= M*M

import joint18 as j
ROOT=Path(__file__).resolve().parent

def atomic_write(path,data):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    fd,p=tempfile.mkstemp(dir=path.parent,prefix=path.name+'.')
    try:
        with os.fdopen(fd,'w',encoding='utf8') as f:json.dump(data,f,separators=(',',':'));f.write('\n')
        os.replace(p,path)
    finally:
        if os.path.exists(p):os.unlink(p)

def discover(task):
    t,v,rounds=task
    _,du,extra=j.discover(t,v,0)
    rec={'t':str(t),'v':str(v),'dual':du,'extra':extra,'witness':'0','halfwidth':'0'}
    val=point_lower(rec)
    if rounds and val<TARGET+Q(1,1000):
        _,du,extra=j.discover(t,v,rounds)
        rr={**rec,'dual':du,'extra':extra};vv=point_lower(rr)
        if vv>val:rec,val=rr,vv
    return rec,val

def search(seed,output,budget,rounds,workers):
    assert __debug__
    if budget<0 or rounds<0 or workers<1:raise ValueError('invalid search limits')
    d=json.loads(Path(seed).read_text());assert Q(d['target'])==TARGET
    if Path(seed).resolve()==(ROOT/'joint_canonical20.json').resolve():
        ext=json.loads((ROOT/'joint_extension21.json').read_text());assert Q(ext['target'])==TARGET
        d['records']+=ext['records'];d['cells']+=ext['cells'];d['redundant']=ext['redundant'];d['uncovered']=ext['uncovered']
    good=parse_cells(d['cells']);red=parse_cells(d.get('redundant',[]));pending=parse_cells(d['uncovered']);partition(good,red+pending)
    assert all(redundant(c) for c in red)
    mom,pending,more_red=classify_moments(pending)
    pending+=mom;red+=more_red
    records={};points={}
    for r in d['records']:
        key=Q(r['t']),Q(r['v']);assert key not in points
        points[key]=point_lower(r);records[key]=r
    assert all(cell_lower(c,points)>=TARGET for c in good)
    attempted={};spent=0
    def save():
        partition(good,red+pending)
        result={'target':str(TARGET),'records':[records[k] for k in sorted(records)],
                'cells':[[str(x) for x in c] for c in sorted(good)],'redundant':[[str(x) for x in c] for c in sorted(red)],
                'uncovered':[[str(x) for x in c] for c in sorted(pending)],'new_points':spent}
        atomic_write(output,result)
        print('certified',len(good),'fraction',float(area(good)/Q(3,5)),'redundant',len(red),'remaining',len(pending),'new points',spent,flush=True)
    def refine():
        nonlocal pending
        new=[];queue=pending[:]
        while queue:
            c=queue.pop()
            if redundant(c):red.append(c);continue
            if moment_cell(c):new.append(c);continue
            if not all(k in points for k in corners(c)):new.append(c);continue
            if cell_lower(c,points)>=TARGET:good.append(c);continue
            a,b,d,e=c
            if min(points[k] for k in corners(c))>=TARGET and min(b-a,e-d)>Q(1,100000):
                # Splitting can request new corners. Stop on missing corners,
                # so this loop remains finite even with zero discovery budget.
                queue.extend(split(c));continue
            new.append(c)
        pending=new
    refine();save()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        while spent<budget:
            keys=[];seen=set()
            # First process completeable cells, and give large cells priority.
            ordered=sorted((c for c in pending if not moment_cell(c)),key=lambda c:(sum(k not in points for k in corners(c)),-(c[1]-c[0])*(c[3]-c[2]),c))
            for c in ordered:
                for k in corners(c):
                    if k not in seen and k not in attempted and (k not in points or points[k]<TARGET):
                        keys.append(k);seen.add(k)
            if not keys:break
            keys=keys[:min(budget-spent,max(4,workers*4))]
            for k,(r,val) in zip(keys,pool.map(discover,[(t,v,rounds) for t,v in keys])):
                attempted[k]=True;spent+=1
                if k not in points or val>points[k]:points[k]=val;records[k]=r
            refine();save()
    return {'spent':spent,'certified':len(good),'redundant':len(red),'uncovered':len(pending)}

if __name__=='__main__':
    # Prevent nested BLAS oversubscription in worker processes, even on Windows.
    os.environ.setdefault('OPENBLAS_NUM_THREADS','1');os.environ.setdefault('OMP_NUM_THREADS','1')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seed',default=str(ROOT/'joint_canonical20.json'));p.add_argument('--output',default=str(ROOT/'joint_cover22_discovered.json'))
    p.add_argument('--budget',type=int,default=500);p.add_argument('--rounds',type=int,default=7);p.add_argument('--workers',type=int,default=3)
    a=p.parse_args();search(a.seed,a.output,a.budget,a.rounds,a.workers)
