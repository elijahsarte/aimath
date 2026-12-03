"""Independent radius-47 replay (no solver dependencies)."""
from radius_cover47 import *
import json
from pathlib import Path
from cover27 import verify_partition
from angular20 import redundant
from wide_cover19 import parse_cells,area
ROOT=Path(__file__).resolve().parent

def sparse(r):
    n=6*len(read('radial_dual17.json')['rows'])+12
    new=dict(r);ext=[];dual=[]
    for i,w in r['dual']:
        if i>=n:
            ext.append(r['extra'][i-n]);i=n+len(ext)-1
        dual.append([i,w])
    new['dual']=dual;new['extra']=ext;return new

def replay(records,refinement=None):
    assert __debug__
    caps=constants();G,L,red,_,_=prepare();cells=[c for g in G for c in g]+L
    if refinement:
        parents=parse_cells(refinement['parents']);children=parse_cells(refinement['children']);assert len(parents)==len(set(parents)) and set(parents)<=set(cells)
        verify_partition(parents,children,[]);cells=[c for c in cells if c not in parents]+children
    full=cells+red;partition(full,[]);slabs=closed_sweep(full);assert all(redundant(c) for c in red)
    old=old_records();new={key(r):r for r in records};assert len(new)==len(records)
    keys=sorted({k for c in cells for k in corners(c)});assert set(new)<=set(keys)
    existing=sorted(set(keys)&set(old))
    with ProcessPoolExecutor(max_workers=4) as pool:
        previous=dict(zip(existing,pool.map(check_record,[old[k] for k in existing],chunksize=8)))
        revised=dict(zip(new,pool.map(check_record,new.values(),chunksize=8)))
        analytic_vals=dict(zip(keys,pool.map(analytic,keys,chunksize=8)))
    vals={k:max(previous.get(k,Q(-1)),revised.get(k,Q(-1)),analytic_vals[k]) for k in keys}
    scores=sorted((cell_lower(c,vals),c) for c in cells)
    return cells,red,slabs,keys,existing,new,vals,scores,caps

def certify():
    data=read('radius_cover47_data.json');target=Q(data['target']);assert Q(data['radius'])==R and target==Q('.4485489')
    # Replay all seven radius certificates exactly, not their stored floating values.
    frontier=read('radius_frontier47.json');assert len(frontier)==7 and len({Q(z['radius']) for z in frontier})==7
    for z in frontier:
        assert key(z['record'])==(Q(0),Q(0)) and point_lower(z['record'],Q(z['radius']))==Q(z['lower'])
    cells,red,slabs,keys,existing,new,vals,scores,caps=replay(data['records'],data)
    good=[c for v,c in scores if v>=target];bad=[c for v,c in scores if v<target]
    assert sorted(good)==sorted(parse_cells(data['certified'])) and sorted(bad)==sorted(parse_cells(data['uncovered']))
    assert not bad, 'Incomplete global partition'
    # Verify actual source list and threshold for the complete fixed-radius cover.
    src=(ROOT/'BlochFresh/VariableRadius47.lean').read_text();assert lean_cells(good) in src
    assert f'({target} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src
    assert 'axiom radius_partition47' in src and f'global_lower47 : Guaranteed ({target})' in src
    return {'radius':str(R),'target':str(target),'antipodal_lower':float(anti()),'minimum_certified':float(min(v for v,c in scores if v>=target)),'minimum_all_cells':float(scores[0][0]),'certified_cells':len(good),'uncovered_cells':len(bad),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'reused_dual_checks':len(existing),'new_dual_checks':len(new),'rational_dual_checks':len(existing)+len(new)+len(frontier),'merged_cells':len(merge_cells(good)),'angular_first_cap':caps[0],'angular_second_cap':caps[1],'certified_area_fraction':str((area(good)+area(red))/Q(3,5))}

def lean_cells(good):
    merged=merge_cells(good);parts=[];names=[]
    for i in range(0,len(merged),40):
        name=f'radiusCells47Part{i//40}';names.append(name);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged[i:i+40]);parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
    parts.append('def radiusCells47 : List (ℝ × ℝ × ℝ × ℝ) := '+' ++ '.join(names));return '\n\n'.join(parts)+'\n'
if __name__=='__main__':print(json.dumps(certify(),indent=2))
