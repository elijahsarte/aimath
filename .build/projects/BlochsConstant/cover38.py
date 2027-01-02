"""Replay the full modulus cover with selective exact bisection of its weakest LP cell."""
from cover37 import *
from cover37 import prepare as prepare37
T=Q('.44851428')
PARENT=(Q(0),Q(1,500),Q(1,2),Q(3,5))
CHILDREN=[(PARENT[0],Q(1,1000),PARENT[2],PARENT[3]),(Q(1,1000),PARENT[1],PARENT[2],PARENT[3])]

def prepare():
    groups,high,low,red,s0,slabs,a,h=prepare37()
    assert groups[9].count(PARENT)==1
    groups[9].remove(PARENT);groups.append(CHILDREN[:])
    verify_partition([PARENT],CHILDREN,[])
    full=[c for g in groups for c in g]+high+low+red
    partition(full,[]);slabs=closed_sweep(full)
    assert h>=T
    return groups,high,low,red,s0,slabs,a,h

def certify():
    assert __debug__
    groups,high,low,red,s0,slabs,a,h=prepare()
    records=records36();new=read('joint_refinement38.json');assert Q(new['target'])==T
    extra={key(r):r for r in new['records']};assert len(extra)==len(new['records']) and not set(extra)&set(records)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    assert set(extra)==set(keys)-set(records);records.update(extra)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW_CAP);assert lo>=T
    with ProcessPoolExecutor(max_workers=4) as pool:
        raw=dict(zip(keys,pool.map(modulus_lower,(records[k] for k in keys),chunksize=8)))
    vals={k:endpoint_lower(k,v,a) for k,v in raw.items()};mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/BisectedCover38.lean').read_text()
    assert lean_list(groups).replace('lpCells30','lpCells38') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and '(5629/10000 : ℝ)^2' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'new_corner_duals':len(extra),'new_lp_cells':len(CHILDREN),'new_cell_minimum':float(min(rotated(c,vals) for c in CHILDREN)),'antipodal_lower':float(a),'high_moment_lower':float(h),'low_moment_lower':float(lo),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
