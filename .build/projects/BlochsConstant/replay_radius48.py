"""Full exact radius replay; use the unchanged revision-47 partition axiom."""
from replay_radius47 import replay,read,key,Q,R,ROOT,old_records,check_record,analytic,parse_cells,lean_cells,ProcessPoolExecutor,corners
from moment_curvature48 import cell_lower48
import json
T=Q(448551,1000000)
def check_old(k,old,prev):
    return max(analytic(k),check_record(old[k]) if k in old else Q(-1),check_record(prev[k]) if k in prev else Q(-1))
def cell_score(task):
    c,p=task;return cell_lower48(c,p)
def certify():
    assert __debug__
    d=read('radius_cover47_data.json');delta=read('radius_delta48.json');assert Q(delta['target'])==T
    prev={key(r):r for r in d['records']};new={key(r):r for r in delta['records']};assert len(new)==len(delta['records'])
    records=prev|new;old=old_records();strict=0
    for k,r in new.items():
        assert check_record(r)>check_old(k,old,prev),k;strict+=1
    cells,red,slabs,keys,existing,merged,vals,scores,caps=replay(list(records.values()),d)
    assert sorted(cells)==sorted(parse_cells(d['certified'])) and not d['uncovered']
    assert lean_cells(cells) in (ROOT/'BlochFresh/VariableRadius47.lean').read_text()
    weak=[c for v,c in scores if v<T]
    with ProcessPoolExecutor(max_workers=4) as pool:
        vs=list(pool.map(cell_score,[(c,{k:vals[k] for k in corners(c)}) for c in weak],chunksize=2))
    z=dict(zip(weak,vs));improvements=sum(z.get(c,v)>v for v,c in scores)
    result=[max(z.get(c,v),v) for v,c in scores];assert min(result)>=T, float(min(result))
    src=(ROOT/'BlochFresh/MomentCurvature48.lean').read_text();assert f'({T} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src and f'global_lower48 : Guaranteed ({T})' in src
    assert 'radiusCovered47' in src and 'radius_partition47 s w' in src
    return {'radius':str(R),'target':str(T),'minimum_all_cells':float(min(result)),'all_corner_checks':len(keys),'certified_cells':len(cells),'redundant_cells':len(red),'closed_slabs':slabs,'uncovered_cells':0,'dual_checks':len(existing)+len(merged)+len(new),'improved_duals':strict,'new_record_keys':len(set(new)-set(prev)),'moment_curvature_cells':len(weak),'curvature_improvements':improvements,'unchanged_partition':True}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
