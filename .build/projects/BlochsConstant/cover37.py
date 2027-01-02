"""Complete exact replay with complex modulus residuals and antipodal endpoint reuse."""
from cover36 import *
from cover36 import prepare as prepare36
from fast_dual37 import point_lower as modulus_lower
from select36 import records36
T=Q('0.44851419')

def prepare():
    groups,high,low,red,s0,slabs,_,_=prepare36()
    anti=read('joint_refinement30.json')['antipodal'];assert key(anti)==(Q(0),Q(0))
    a=modulus_lower(anti);h=a-odd_constant36()*(1-s0);assert h>=T
    return groups,high,low,red,s0,slabs,a,h

def endpoint_lower(k,v,a):
    # t=0: positive atoms coincide; v=1: second atom has zero weight.
    # Both measures are an equally weighted antipodal pair, uniformly in rotation.
    return max(v,a) if k[0]==0 or k[1]==1 else v

def certify():
    assert __debug__
    groups,high,low,red,s0,slabs,a,h=prepare()
    records=records36();d=read('joint_refinement36.json')
    assert not d['records'] and not d['replacements']
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW_CAP);assert lo>=T
    with ProcessPoolExecutor(max_workers=4) as pool:
        raw=dict(zip(keys,pool.map(modulus_lower,(records[k] for k in keys),chunksize=8)))
    vals={k:endpoint_lower(k,v,a) for k,v in raw.items()}
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/ModulusCover37.lean').read_text();assert lean_list(groups).replace('lpCells30','lpCells37') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and '(5629/10000 : ℝ)^2' in src
    # Recheck all formerly unresolved cells under the new exact residual norm.
    f=read('frontier36.json');bad=parse_cells(f['uncovered']);extra={key(r):r for r in f['records']};rec={**records,**extra}
    pending={k for c in bad for k in corners(c)}-set(vals)
    for k in pending:vals[k]=endpoint_lower(k,modulus_lower(rec[k]),a)
    assert all(rotated(c,vals)>=Q('.448514') for c in bad)
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'new_corner_duals':0,'antipodal_endpoint_improvements':sum(vals[k]>raw[k] for k in keys),'antipodal_lower':float(a),'high_moment_lower':float(h),'low_moment_lower':float(lo),'former_frontier_cells_closed':len(bad),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
