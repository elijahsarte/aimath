"""Replay revision 32 geometry at the stricter radius and actual low-band cap."""
from cover31 import *
T=Q('0.44851356')
LOW_CAP=Q('0.5629')

from cover32 import prepare as prepare32, lean_list32

def prepare(data=None):
    groups,high,low,red,s0,slabs,a,h=prepare32(data)
    low_max=max(moment_bounds(c)[1] for c in low)
    assert low_max<=LOW_CAP**2
    assert h>=T
    return groups,high,low,red,s0,slabs,a,h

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
    constants([planes[7]]);assert band_check(planes,Q(1),CAP,LOW_CAP)>=T
    with ProcessPoolExecutor(max_workers=4) as pool:
        vals=dict(zip(keys,pool.map(point_lower,(old[k] for k in keys),chunksize=8)))
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src32=(ROOT/'BlochFresh/RefinedCover32.lean').read_text();assert lean_list32(groups) in src32
    assert f'({s0} : ℝ)^2' in src32
    src=(ROOT/'BlochFresh/TightMomentCover33.lean').read_text()
    assert 'lpCovered32 t v' in src and 'highMoment32 t v' in src
    assert '(5629/10000 : ℝ)^2' in src and '(11212839/25000000 : ℝ) ≤ jointProjection18' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'reused_lp_cells':sum(map(len,groups)),'low_moment_cap':str(LOW_CAP),'max_low_moment_squared':str(max(moment_bounds(c)[1] for c in low)),'low_moment_lower':float(band_check(planes,Q(1),CAP,LOW_CAP)),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'new_corner_duals':0,'reused_revision32_corner_duals':len(extra),'replacement_duals':len(replacements),'all_corner_checks':len(vals),'antipodal_lower':float(a),'odd_constant':float(odd_constant31()),'high_moment_floor':str(s0),'high_moment_lower':float(h),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
