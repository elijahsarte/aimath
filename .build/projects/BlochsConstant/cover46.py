"""Full exact replay, joint parity budget and two-dimensional interpolation."""
from cover45 import *
from cover45 import prepare as prepare45
from bernstein46 import cell_lower46
from joint_parseval46 import lower as parity_lower
T=Q('.44853825')

def prepare():
    groups,low,red,slabs,a=prepare45()
    d=read('joint_refinement46.json');assert Q(d['target'])==T and not d['uncovered']
    parents=[]
    for i,coords in d['parents']:
        c=tuple(map(Q,coords));assert groups[i].count(c)==1
        groups[i].remove(c);parents.append(c)
    children=parse_cells(d['children']);verify_partition(parents,children,[])
    groups.append(children)
    full=[c for g in groups for c in g]+low+red
    partition(full,[]);slabs=closed_sweep(full)
    return groups,low,red,slabs,a

def certify():
    assert __debug__
    groups,low,red,slabs,a=prepare();p1,p2=constants45()
    records=records36()
    for n in range(38,46):records.update({key(r):r for r in read(f'joint_refinement{n}.json')['records']})
    replacements=[]
    for n in range(42,47):
        d=read(f'joint_refinement{n}.json');rr={key(r):r for r in d['replacements']};assert len(rr)==len(d['replacements']);replacements.append(rr)
    d=read('joint_refinement46.json');extra={key(r):r for r in d['records']};latest=replacements[-1]
    assert len(extra)==len(d['records']) and not set(extra)&set(records) and set(latest)<=set(records)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    assert set(extra)<=set(keys) and all(set(rr)<=set(keys) for rr in replacements)
    records.update(extra)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW41);assert lo>=T
    replay=[k for k in keys if k in records]
    with ProcessPoolExecutor(max_workers=4) as pool:
        raw=dict(zip(replay,pool.map(residual_lower41,(records[k] for k in replay),chunksize=8)))
        checked=[dict(zip(rr,pool.map(residual_lower41,rr.values(),chunksize=4))) for rr in replacements]
    C39=parseval_constant();vals={};local=0;analytic=0;strict=0;parity=0
    for k in keys:
        if k[0]==0 or k[1]==1:v=a
        else:v=a-C39*(1-point_s(k))
        if k in raw:
            old=max([raw[k]]+[r.get(k,raw[k]) for r in checked[:-1]])
            if k in checked[-1]:strict+=checked[-1][k]>old
            v=max(v,old,checked[-1].get(k,old))
        else:analytic+=1
        if v<Q('.44856') and k[0]!=0 and k[1]!=1:
            n=a-odd_penalty(*k)
            if n>v:local+=1;v=n
        if v<Q('.44854'):
            z=parity_lower(*k,a)
            if z>v:parity+=1;v=z
        vals[k]=v
    mins=[];improvements=0;bern=0
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            values=[]
            for c in g:
                old=fun(c,vals);v=old
                if old<Q('.448539'):
                    old=max(old,edge_lower(c,vals));v=max(old,new_lower(c,vals));improvements+=v>old
                    z=cell_lower46(c,vals)
                    if z>v:bern+=1;v=z
                assert v>=T,(i,tuple(map(str,c)),float(v));values.append(v)
            mins.append(float(min(values)))
    src=(ROOT/'BlochFresh/ParityCover46.lean').read_text()
    assert lean_list(groups).replace('lpCells30','lpCells46') in src
    assert f'({T} : ℝ) ≤ jointProjection18' in src and f'({LOW41} : ℝ)^2' in src
    assert 'lpCovered46 t v ∨ lowMoment46 t v' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'analytic_only_corners':analytic,'rational_dual_checks':len(replay)+sum(map(len,checked)),'new_corner_duals':len(extra),'replacement_duals':len(latest),'strict_dual_improvements':strict,'new_lp_cells':len(groups[-1]),'refined_parents':len(d['parents']),'curvature_improvements':improvements,'bernstein_improvements':bern,'parity_improvements':parity,'local_odd_improvements':local,'antipodal_lower':float(a),'low_moment_lower':float(lo),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
