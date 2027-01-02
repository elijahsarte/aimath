"""Independent complete radius-.590 replay with exact box/ellipsoid residuals and local subdivisions."""
from replay_radius49 import *
from ellipsoid50 import point_lower50
from moment_curvature48 import cell_lower48
from cover27 import verify_partition
T51=Q('.44855148')
T=Q('.4485575')
T55=Q('.4485587')
T56=Q('1121399/2500000')
T57=Q('560701/1250000')
T58=Q('11214067/25000000')
T59=Q('22428203/50000000')
SEARCH_TARGET=Q('.448563')
from conditional_cover56 import lower as conditional_lower,analytic52,THRESHOLD
from conditional52 import replay as replay_coefficients
from shifted56 import certify_shift
from circular52 import point_lower52

def record50(r):return point_lower50(r,R)
def score50(task):
    c,p=task;return max(cell_lower(c,p),cell_lower48(c,p))

def certify(check_source=True):
    assert __debug__
    d=read('radius_cover47_data.json');delta=read('radius_delta50.json');assert Q(delta['target'])==Q('.44855145'); newest=read('radius_delta51.json');assert Q(newest['target'])==T51
    prev={key(r):r for r in d['records']}
    for n in (48,49):prev.update({key(r):r for r in read(f'radius_delta{n}.json')['records']})
    old=old_records();A=antipodal49()
    cells,red,slabs,keys,existing,merged,V,scores,caps=replay(list(prev.values()),d)
    assert sorted(cells)==sorted(parse_cells(d['certified'])) and not d['uncovered']
    assert lean_cells(cells) in (ROOT/'BlochFresh/VariableRadius47.lean').read_text()
    parents=parse_cells(delta['parents']);children=parse_cells(delta['children']);assert set(parents)<=set(cells)
    verify_partition(parents,children,[])
    assert all(sum(p[0]<=c[0] and c[1]<=p[1] and p[2]<=c[2] and c[3]<=p[3] for p in parents)==1 for c in children)
    allcells=[c for c in cells if c not in parents]+children
    partition(allcells+red,[]);newslabs=closed_sweep(allcells+red)
    allkeys=sorted({k for c in allcells for k in corners(c)}|set(keys))
    extra={key(r):r for r in delta['records']};assert len(extra)==len(delta['records']) and set(extra)<=set(allkeys)
    select={tuple(map(Q,k)) for k in delta['strengthen']};assert select<=set(allkeys)
    with ProcessPoolExecutor(max_workers=4) as pool:
        av=list(pool.map(analytic49,allkeys,chunksize=8))
    V={k:max(V.get(k,Q(-1)),v) for k,v in zip(allkeys,av)}
    baseline=V.copy();pairs=[(k,r) for k in sorted(select) for r in (old.get(k),prev.get(k)) if r is not None]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for (k,r),v in zip(pairs,pool.map(record50,[r for k,r in pairs],chunksize=4)):V[k]=max(V[k],v)
        strong=sum(V[k]>baseline[k] for k in select)
        improved=0
        for k,v in zip(extra,pool.map(record50,extra.values(),chunksize=4)):
            improved+=int(v>V[k]);V[k]=max(V[k],v)
    newer={key(r):r for r in newest['records']};assert len(newer)==len(newest['records']) and set(newer)<=set(allkeys)
    sel51={tuple(map(Q,k)) for k in newest['strengthen']};assert sel51<=set(allkeys)
    prior=V.copy()
    candidates=[(k,r) for k in sorted(sel51) for r in (old.get(k),prev.get(k),extra.get(k)) if r is not None]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for (k,r),v in zip(candidates,pool.map(record50,[r for k,r in candidates],chunksize=4)):V[k]=max(V[k],v)
        added=0
        for k,v in zip(newer,pool.map(record50,newer.values(),chunksize=4)):
            added+=int(v>V[k]);V[k]=max(V[k],v)
    count51=sum(V[k]>prior[k] for k in V)
    # Reconstruct all baseline bounds, then restrict to functions whose every
    # antipodal projection is at least the threshold. Recheck the exact
    # shifted-circle proof as a logically separate case of the global argument.
    shift=certify_shift(); coeffs=replay_coefficients()
    data=read('conditional_cover52_data.json');assert Q(data['threshold'])==Q('.44856') and Q(data['target'])==Q('.448555')
    records52={key(r):r for r in data['records']};assert len(records52)==len(data['records']) and set(records52)<=set(allkeys)
    scores=[(cell_lower(c,V),c) for c in allcells];weak=[c for v,c in scores if v<SEARCH_TARGET]
    selected=sorted({k for c in weak for k in corners(c)})
    before=V.copy()
    # Circular support aggregation: independently recheck existing records at
    # all selected points. This is optional strengthening, not an assumption.
    versions52=[(k,r) for k in selected for r in (old.get(k),prev.get(k),extra.get(k),newer.get(k)) if r is not None]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for (k,r),v in zip(versions52,pool.map(circular_record,[r for k,r in versions52],chunksize=8)):
            V[k]=max(V[k],v)
        circular_improvements=sum(V[k]>before[k] for k in selected)
        oldV=V.copy()
        for k,v in zip(selected,pool.map(analytic52,selected,chunksize=8)):V[k]=max(V[k],v)
        analytic_improvements=sum(V[k]>oldV[k] for k in selected)
        num=0
        for k,v in zip(records52,pool.map(conditional_lower,records52.values(),chunksize=4)):
            num+=int(v>V[k]);V[k]=max(V[k],v)
    new54={key(r):r for r in read('conditional54_data.json')}
    assert len(new54)==len(read('conditional54_data.json')) and set(new54)<=set(allkeys)
    gains54=0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k,v in zip(new54,pool.map(conditional_lower,new54.values(),chunksize=4)):
            gains54+=int(v>V[k]);V[k]=max(V[k],v)
    new56={key(r):r for r in read('conditional56_data.json')}
    assert len(new56)==len(read('conditional56_data.json')) and set(new56)<=set(allkeys)
    gains56=0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k,v in zip(new56,pool.map(conditional_lower,new56.values(),chunksize=4)):
            gains56+=int(v>V[k]);V[k]=max(V[k],v)
    new57={key(r):r for r in read('conditional57_data.json')}
    assert len(new57)==len(read('conditional57_data.json')) and set(new57)<=set(allkeys)
    gains57=0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k,v in zip(new57,pool.map(conditional_lower,new57.values(),chunksize=4)):
            gains57+=int(v>V[k]);V[k]=max(V[k],v)
    new58={key(r):r for r in read('conditional58_data.json')}
    assert len(new58)==len(read('conditional58_data.json')) and set(new58)<=set(allkeys)
    gains58=0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k,v in zip(new58,pool.map(conditional_lower,new58.values(),chunksize=4)):
            gains58+=int(v>V[k]);V[k]=max(V[k],v)
    new59={key(r):r for r in read('conditional59_data.json')}
    assert len(new59)==len(read('conditional59_data.json')) and set(new59)<=set(allkeys)
    gains59=0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k,v in zip(new59,pool.map(conditional_lower,new59.values(),chunksize=4)):
            gains59+=int(v>V[k]);V[k]=max(V[k],v)
    scores=[(cell_lower(c,V),c) for c in allcells];weak=[c for v,c in scores if v<max(SEARCH_TARGET,T59)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        z=dict(zip(weak,pool.map(score50,[(c,{k:V[k] for k in corners(c)}) for c in weak],chunksize=2)))
    result=sorted((max(v,z.get(c,v)),c) for v,c in scores)
    print('weakest59:',[(float(v),tuple(map(str,c))) for v,c in result[:12]],flush=True)
    assert result[0][0]>=T,float(result[0][0])
    assert result[0][0]>=T55,float(result[0][0])
    assert result[0][0]>=T56,float(result[0][0])
    assert result[0][0]>=T57,float(result[0][0])
    assert result[0][0]>=T58,float(result[0][0])
    assert result[0][0]>=T59,float(result[0][0])
    if check_source:
        check_sources56()
        check_sources57()
        check_sources58()
        check_sources59()
    return {'target59':str(T59),'new_dual_checks59':len(new59),'new_dual_improvements59':gains59,'target58':str(T58),'new_dual_checks58':len(new58),'new_dual_improvements58':gains58,'target57':str(T57),'new_dual_checks57':len(new57),'new_dual_improvements57':gains57,'target56':str(T56),'new_dual_checks56':len(new56),'new_dual_improvements56':gains56,'target55':str(T55),'minimum_all_cells_exact':str(result[0][0]),'new_dual_checks54':len(new54),'new_dual_improvements54':gains54,'radius':str(R),'target':str(T),'minimum_all_cells':float(result[0][0]),'antipodal_threshold':str(THRESHOLD),'all_corner_checks':len(allkeys),'certified_parent_cells':len(cells),'certified_leaf_cells':len(allcells),'redundant_cells':len(red),'closed_slabs':newslabs,'uncovered_cells':0,'selected_corners':len(selected),'circular_rechecks':len(versions52),'circular_improved_corners':circular_improvements,'analytic_improved_corners':analytic_improvements,'conditional_dual_checks':len(records52),'conditional_dual_improvements':num,'moment_curvature_cells':len(weak),'shifted':shift,'conditional_coefficient_checks':coeffs['checks']}

def check_sources56():
    src=(ROOT/'BlochFresh/ConditionalShift56.lean').read_text()
    assert f'({T56} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src
    assert f'global_lower56 : Guaranteed ({T56})' in src
    assert f'({Q(".4486")} : ℝ) ≤' in src
    assert 'Schlicht f (2243/5000)' in src
    assert all(x in src for x in ('radiusCovered47','radius_partition47 s w','antipodalProjection52','897141/2000000','shifted_region56','shifted_projection56','59/100','11/80','151/1000'))

def circular_record(r):return point_lower52(r,R)
def check_sources57():
    src=(ROOT/'BlochFresh/ConditionalShift57.lean').read_text()
    assert f'({T57} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src
    assert f'global_lower57 : Guaranteed ({T57})' in src
    assert all(x in src for x in ('radiusCovered47','radius_partition47 s w','antipodalProjection52','897141/2000000','shifted_region56','59/100'))

def check_sources58():
    src=(ROOT/'BlochFresh/ConditionalShift58.lean').read_text()
    assert f'({T58} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src
    assert f'global_lower58 : Guaranteed ({T58})' in src
    assert all(x in src for x in ('radiusCovered47','radius_partition47 s w','antipodalProjection52','897141/2000000','shifted_region56','59/100'))

def check_sources59():
    src=(ROOT/'BlochFresh/ConditionalShift59.lean').read_text()
    assert f'({T59} : ℝ) ≤ jointProjectionRadius47 (59/100)' in src
    assert f'global_lower59 : Guaranteed ({T59})' in src
    assert all(x in src for x in ('radiusCovered47','radius_partition47 s w','antipodalProjection52','897141/2000000','shifted_region56','59/100'))

if __name__=='__main__':print(json.dumps(certify(),indent=2))
