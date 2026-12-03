"""Exact replay: odd-only paired-dual redistribution and precision refinement."""
from cover43 import *
from cover43 import prepare as prepare43
from edge43 import cell_lower as edge_lower
T=Q('.4485376')
def prepare():
    groups,high,low,red,s0,slabs,a,h=prepare43()
    d=read('joint_refinement44.json');assert Q(d['target'])==T and not d['uncovered']
    parents=[]
    for i,coords in d['parents']:
        c=tuple(map(Q,coords));assert groups[i].count(c)==1
        groups[i].remove(c);parents.append(c)
    children=parse_cells(d['children']);verify_partition(parents,children,[])
    groups.append(children)
    full=[c for g in groups for c in g]+high+low+red
    partition(full,[]);slabs=closed_sweep(full)
    assert h>=T
    return groups,high,low,red,s0,slabs,a,h

def certify():
    assert __debug__
    groups,high,low,red,s0,slabs,a,h=prepare()
    records=records36()
    for n in (38,39,40,41,42,43):records.update({key(r):r for r in read(f'joint_refinement{n}.json')['records']})
    prev={key(r):r for r in read('joint_refinement42.json')['replacements']}
    older={key(r):r for r in read('joint_refinement43.json')['replacements']}
    d=read('joint_refinement44.json');extra={key(r):r for r in d['records']};replace={key(r):r for r in d['replacements']}
    assert len(extra)==len(d['records']) and len(replace)==len(d['replacements'])
    assert not set(extra)&set(records) and set(replace)<=set(records)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    missing=set(keys)-set(records);assert set(extra)<=missing and set(replace)<=set(keys) and set(prev)<=set(keys) and set(older)<=set(keys)
    assert all(k[0]==0 or k[1]==1 for k in missing-set(extra));records.update(extra)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW41);assert lo>=T
    replay=[k for k in keys if k in records]
    with ProcessPoolExecutor(max_workers=4) as pool:
        raw=dict(zip(replay,pool.map(residual_lower41,(records[k] for k in replay),chunksize=8)))
        revised=dict(zip(prev,pool.map(residual_lower41,prev.values(),chunksize=4)))
        prior43=dict(zip(older,pool.map(residual_lower41,older.values(),chunksize=4)))
        latest=dict(zip(replace,pool.map(residual_lower41,replace.values(),chunksize=4)))
    C39=parseval_constant();vals={};local=0
    for k in keys:
        if k not in raw:vals[k]=a;continue
        v=max(endpoint_lower(k,max(raw[k],revised.get(k,raw[k]),prior43.get(k,raw[k]),latest.get(k,raw[k])),a),a-C39*(1-point_s(k)))
        if v<Q('.44856'):
            n=a-odd_penalty(*k)
            if n>v:local+=1;v=n
        vals[k]=v
    mins=[];edge_improvements=0
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            values=[]
            for c in g:
                old=fun(c,vals);v=old
                if old<Q('.448539'):
                    v=max(old,edge_lower(c,vals));edge_improvements+=v>old
                assert v>=T,(i,tuple(map(str,c)),float(v));values.append(v)
            mins.append(float(min(values)))
    src=(ROOT/'BlochFresh/RebalancedCover44.lean').read_text()
    assert lean_list(groups).replace('lpCells30','lpCells44') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and f'({LOW41} : ℝ)^2' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'rational_dual_checks':len(replay)+len(revised)+len(prior43)+len(latest),'new_corner_duals':len(extra),'replacement_duals':len(latest),'strict_dual_improvements':sum(v>max(raw[k],revised.get(k,raw[k]),prior43.get(k,raw[k])) for k,v in latest.items()),'new_lp_cells':len(groups[-1]),'refined_parents':len(d['parents']),'edge_improvements':edge_improvements,'local_odd_improvements':local,'high_moment_floor':str(s0),'high_moment_lower':float(h),'antipodal_lower':float(a),'low_moment_lower':float(lo),'low_moment_cap':str(LOW41),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
