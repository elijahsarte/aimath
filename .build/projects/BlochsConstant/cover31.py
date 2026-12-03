"""Exact complete replay at .448512 with published a3 cap and sharpened odd tail."""
from cover30 import *
from cover30 import prepare as prepare30
T=Q('0.448512')

def odd_constant31():
    x=R*R
    # k=3: |a3|<=3.2888; k>=5: |ak|/(k+1)<=1.36*7/6.
    return Q(32888,10000)/2*x*x+Q(119,75)*x*(2*x/(1-x)**3-2*x)

def prepare(data=None):
    d=read('joint_refinement31.json') if data is None else data
    assert Q(d['target'])==T and not d['uncovered']
    groups,high,low,red,_,_,a,_=prepare30()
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

def lean_list31(groups):
    return lean_list(groups).replace('lpCells30','lpCells31')

def certify(data=None):
    assert __debug__
    d=read('joint_refinement31.json') if data is None else data
    groups,high,low,red,s0,slabs,a,h=prepare(d)
    records,_=frontier();records+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']+read('joint_refinement30.json')['records']
    old={key(r):r for r in records};assert len(old)==len(records)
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
    src=(ROOT/'BlochFresh/SharpOddCover31.lean').read_text();assert lean_list31(groups) in src
    assert f'({s0} : ℝ)^2' in src and '(56064/125000 : ℝ) ≤ jointProjection18' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'new_lp_cells':len(groups[-1]),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'new_corner_duals':len(extra),'replacement_duals':len(replacements),'all_corner_checks':len(vals),'antipodal_lower':float(a),'odd_constant':float(odd_constant31()),'high_moment_floor':str(s0),'high_moment_lower':float(h),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
