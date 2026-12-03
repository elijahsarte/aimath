"""Exact complete replay at .4485135 with selective refinement and preserved certificates."""
from cover31 import *
from cover31 import prepare as prepare31
T=Q('0.4485135')

def prepare(data=None):
    d=read('joint_refinement32.json') if data is None else data
    assert Q(d['target'])==T and not d['uncovered']
    groups,high,low,red,_,_,a,_=prepare31()
    keep=[parse_cells(g) for g in d['keep']];assert len(keep)==len(groups)
    assert all(set(k)<=set(g) for k,g in zip(keep,groups))
    parents=[c for k,g in zip(keep,groups) for c in g if c not in set(k)]+high
    assert set(parents)==set(parse_cells(d['parents']))
    new=parse_cells(d['cells']);band=parse_cells(d['band']);verify_partition(parents,new,band)
    keep.append(new)
    full=[c for g in keep for c in g]+band+low+red;partition(full,[]);slabs=closed_sweep(full)
    assert all(redundant(c) for c in red) and all(moment_bounds(c)[1]<=M*M for c in low)
    s0=min(map(s_floor,band));h=a-odd_constant31()*(1-s0);assert h>=T
    return keep,band,low,red,s0,slabs,a,h

def lean_list32(groups):
    return lean_list(groups).replace('lpCells30','lpCells32')

def certify(data=None):
    assert __debug__
    d=read('joint_refinement32.json') if data is None else data
    groups,high,low,red,s0,slabs,a,h=prepare(d)
    records,_=frontier();records+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']+read('joint_refinement30.json')['records']+read('joint_refinement31.json')['records']
    old={key(r):r for r in records};assert len(old)==len(records)
    for r in read('joint_refinement31.json')['replacements']:
        k=key(r);assert k in old and point_lower(r)>point_lower(old[k]);old[k]=r
    extra={key(r):r for r in d['records']};assert len(extra)==len(d['records']) and not set(extra)&set(old)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    assert set(extra)==set(keys)-set(old)
    replacements={key(r):r for r in d['replacements']};assert len(replacements)==len(d['replacements']) and set(replacements)<=set(old)&set(keys)
    assert all(point_lower(r)>point_lower(old[k]) for k,r in replacements.items())
    old.update(extra);old.update(replacements)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);assert band_check(planes,Q(1),CAP,M)>=T
    with ProcessPoolExecutor(max_workers=4) as pool:
        vals=dict(zip(keys,pool.map(point_lower,(old[k] for k in keys),chunksize=8)))
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/RefinedCover32.lean').read_text();assert lean_list32(groups) in src
    assert f'({s0} : ℝ)^2' in src and '(897027/2000000 : ℝ) ≤ jointProjection18' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'new_lp_cells':len(groups[-1]),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'new_corner_duals':len(extra),'replacement_duals':len(replacements),'all_corner_checks':len(vals),'antipodal_lower':float(a),'odd_constant':float(odd_constant31()),'high_moment_floor':str(s0),'high_moment_lower':float(h),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
