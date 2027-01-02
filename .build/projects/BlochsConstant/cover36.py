"""Exact complete tighter-margin replay and separately checked partial frontier."""
from cover35 import *
from cover35 import prepare as prepare35
from cover30 import lean_list
T=Q('.448513903')

def odd_constant36():
    # Exact first 18 odd terms, remaining tail bounded by revision-31 ratio.
    from radial17 import bound
    x=R*R
    return odd_constant31()-sum((Q(119,75)-bound(2*m+1)/(2*m+2))*m*(m+1)*x**(m+1) for m in range(3,20))

def prepare(data=None):
    d=read('joint_refinement36.json') if data is None else data
    assert Q(d['target'])==T and not d['uncovered']
    groups,high,low,red,_,_,a,_=prepare35()
    keep=[parse_cells(g) for g in d['keep']];assert len(keep)==len(groups)
    assert all(len(k)==len(set(k)) and set(k)<=set(g) for k,g in zip(keep,groups))
    parents=[c for k,g in zip(keep,groups) for c in g if c not in set(k)]+high
    assert set(parents)==set(parse_cells(d['parents'])) and len(parents)==len(d['parents'])
    new=parse_cells(d['cells']);band=parse_cells(d['band']);verify_partition(parents,new,band)
    keep.append(new)
    full=[c for g in keep for c in g]+band+low+red;partition(full,[]);slabs=closed_sweep(full)
    assert all(redundant(c) for c in red) and all(moment_bounds(c)[1]<=LOW_CAP**2 for c in low)
    s0=min(map(s_floor,band));h=a-odd_constant36()*(1-s0);assert h>=T
    return keep,band,low,red,s0,slabs,a,h

def certify(data=None):
    assert __debug__
    d=read('joint_refinement36.json') if data is None else data
    groups,high,low,red,s0,slabs,a,h=prepare(d)
    records,_=frontier();records+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']+read('joint_refinement30.json')['records']+read('joint_refinement31.json')['records']+read('joint_refinement32.json')['records']+read('joint_refinement34.json')['records']+read('joint_refinement35.json')['records']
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
    # Partial frontier at .448514; coverage gaps are explicitly retained.
    f=read('frontier36.json');target=Q(f['target']);assert target==Q('.448514')
    fg,fh,_,_,_,_,_,_=prepare35()
    kept=[parse_cells(g) for g in f['keep']];assert len(kept)==len(fg)
    assert all(len(k)==len(set(k)) and set(k)<=set(g) for k,g in zip(kept,fg))
    parents=[c for k,g in zip(kept,fg) for c in g if c not in set(k)]+fh
    assert set(parents)==set(parse_cells(f['parents'])) and len(parents)==len(f['parents'])
    good=parse_cells(f['cells']);band=parse_cells(f['band']);bad=parse_cells(f['uncovered'])
    assert bad
    verify_partition(parents,good+bad,band)
    extras={key(r):r for r in f['records']};assert len(extras)==len(f['records']) and not set(extras)&set(old)
    needed={k for c in good for k in corners(c)}
    for k in needed:
        if k not in vals:vals[k]=point_lower(extras[k] if k in extras else old[k])
    for i,g in enumerate(kept):
        fun=original if i<2 else curved if i<7 else rotated
        assert all(fun(c,vals)>=target for c in g)
    assert all(rotated(c,vals)>=target for c in good)
    assert all(a-odd_constant36()*(1-s_floor(c))>=target for c in band)
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/AdaptiveMomentCover36.lean').read_text();assert lean_list(groups).replace('lpCells30','lpCells36') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and '(5629/10000 : ℝ)^2' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'new_lp_cells':len(groups[-1]),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'new_corner_duals':len(extra),'all_corner_checks':len(keys),'frontier_target':str(target),'frontier_new_cells':len(good),'frontier_uncovered':len(bad),'frontier_new_duals':len(needed&set(extras)),'odd_constant':float(odd_constant36()),'antipodal_lower':float(a),'high_moment_floor':str(s0),'high_moment_lower':float(h),'low_moment_lower':float(lo),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
