"""Exact selective partition refinement of revision 34, using new corner duals."""
from cover34 import *
from cover34 import prepare as prepare34
from cover30 import lean_list
T=Q('.4485139')

def prepare(data=None):
    d=read('joint_refinement35.json') if data is None else data
    assert Q(d['target'])==T and not d['uncovered']
    groups,high,low,red,_,_,a,_=prepare34()
    keep=[parse_cells(g) for g in d['keep']];assert len(keep)==len(groups)
    assert all(len(k)==len(set(k)) and set(k)<=set(g) for k,g in zip(keep,groups))
    parents=[c for k,g in zip(keep,groups) for c in g if c not in set(k)]+high
    assert set(parents)==set(parse_cells(d['parents'])) and len(parents)==len(d['parents'])
    new=parse_cells(d['cells']);band=parse_cells(d['band']);verify_partition(parents,new,band)
    keep.append(new)
    full=[c for g in keep for c in g]+band+low+red;partition(full,[]);slabs=closed_sweep(full)
    assert all(redundant(c) for c in red) and all(moment_bounds(c)[1]<=LOW_CAP**2 for c in low)
    s0=min(map(s_floor,band));h=a-odd_constant31()*(1-s0);assert h>=T
    return keep,band,low,red,s0,slabs,a,h

def certify(data=None):
    assert __debug__
    d=read('joint_refinement35.json') if data is None else data
    groups,high,low,red,s0,slabs,a,h=prepare(d)
    records,_=frontier();records+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']+read('joint_refinement30.json')['records']+read('joint_refinement31.json')['records']+read('joint_refinement32.json')['records']+read('joint_refinement34.json')['records']
    old={key(r):r for r in records};assert len(old)==len(records)
    for rev in (31,32):
        for r in read(f'joint_refinement{rev}.json')['replacements']:
            k=key(r);assert k in old and point_lower(r)>point_lower(old[k]);old[k]=r
    extra={key(r):r for r in d['records']};assert len(extra)==len(d['records']) and not set(extra)&set(old)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    assert set(extra)==set(keys)-set(old) and not d['replacements'];old.update(extra)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW_CAP);assert lo>=T
    with ProcessPoolExecutor(max_workers=4) as pool:
        vals=dict(zip(keys,pool.map(point_lower,(old[k] for k in keys),chunksize=8)))
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/AdaptiveMomentCover35.lean').read_text();assert lean_list(groups).replace('lpCells30','lpCells35') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and '(5629/10000 : ℝ)^2' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'new_lp_cells':len(groups[-1]),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'new_corner_duals':len(extra),'all_corner_checks':len(vals),'antipodal_lower':float(a),'high_moment_floor':str(s0),'high_moment_lower':float(h),'low_moment_lower':float(lo),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
