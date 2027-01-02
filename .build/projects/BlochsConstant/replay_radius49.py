"""Independent exact replay of the refined antipodal and angular certificates."""
from replay_radius47 import *
from moment_curvature48 import cell_lower48
from radius_cover47 import caps as parity_caps, moments
from radial17 import upper_sqrt
from functools import lru_cache
T=Q(8971027,20000000)

@lru_cache(maxsize=1)
def antipodal49():
    d=read('radius_delta49.json')['frontier'];assert len(d)==6 and len({Q(x['radius']) for x in d})==6
    for x in d:
        assert key(x['record'])==(Q(0),Q(0)) and point_lower(x['record'],Q(x['radius']))==Q(x['lower'])
    A=next(Q(x['lower']) for x in d if Q(x['radius'])==R)
    assert A>anti()
    return A

def analytic49(k):
    A=antipodal49();t,v=k
    if t==0 or v==1:return A
    ms=moments(t,v);best=None
    for rho in map(Q,['.80','.82','.84','.86','.88']):
        cap,ev,odd,tail=parity_caps(rho);S=sum(odd[j]*m for j,m in ms.items())+tail
        d=upper_sqrt(S*cap)
        if A+d<R:d=min(d,upper_sqrt(S*max(Q(0),cap-(R-A-d)**2/ev)))
        best=d if best is None else min(best,d)
    return A-best

def cell_score(task):
    c,p=task;return cell_lower48(c,p)

def certify():
    assert __debug__
    d=read('radius_cover47_data.json');delta=read('radius_delta49.json');assert Q(delta['target'])==T
    prev={key(r):r for r in d['records']};prev.update({key(r):r for r in read('radius_delta48.json')['records']})
    new={key(r):r for r in delta['records']};assert len(new)==len(delta['records'])
    A=antipodal49();old=old_records()
    # All replacement records must independently improve the previous exact dual and both analytic estimates.
    for k,r in new.items():
        assert check_record(r)>max(analytic(k),analytic49(k),check_record(old[k]) if k in old else Q(-1),check_record(prev[k]) if k in prev else Q(-1)),k
    records=prev|new
    cells,red,slabs,keys,existing,merged,vals,scores,caps=replay(list(records.values()),d)
    assert sorted(cells)==sorted(parse_cells(d['certified'])) and not d['uncovered']
    assert lean_cells(cells) in (ROOT/'BlochFresh/VariableRadius47.lean').read_text()
    with ProcessPoolExecutor(max_workers=4) as pool:
        p=list(pool.map(analytic49,keys,chunksize=8))
    improved=sum(z>vals[k] for k,z in zip(keys,p))
    vals={k:max(vals[k],z) for k,z in zip(keys,p)}
    scores=[(cell_lower(c,vals),c) for c in cells];weak=[c for v,c in scores if v<T]
    with ProcessPoolExecutor(max_workers=4) as pool:
        vs=list(pool.map(cell_score,[(c,{k:vals[k] for k in corners(c)}) for c in weak],chunksize=2))
    z=dict(zip(weak,vs));result=[max(z.get(c,v),v) for v,c in scores];assert min(result)>=T,float(min(result))
    src=(ROOT/'BlochFresh/AntipodalRefinement49.lean').read_text();assert f'({T} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src and f'global_lower49 : Guaranteed ({T})' in src
    assert 'radiusCovered47' in src and 'radius_partition47 s w' in src
    return {'radius':str(R),'target':str(T),'minimum_all_cells':float(min(result)),'antipodal_lower':float(A),'all_corner_checks':len(keys),'certified_cells':len(cells),'redundant_cells':len(red),'closed_slabs':slabs,'uncovered_cells':0,'dual_checks':len(existing)+len(merged)+len(new)+6,'strict_dual_improvements':len(new),'analytic_corner_improvements':improved,'moment_curvature_cells':len(weak),'unchanged_partition':True}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
