"""Exact fine-grid antipodal certificate, tightened moment bands and refined partition."""
from cover40 import *
from cover40 import prepare as prepare40
from fast_dual41 import point_lower as residual_lower41
from math import isqrt
from radial17 import upper_sqrt
import joint18 as j
T=Q('.448525')
LOW41=Q('.5608')
def high_floor41(c):
    t,b,v,e=c
    x=b*b
    assert 0<=t<b<=Q(3,20) and 0<=v<e<=1
    assert 1-3*x-3*x*x>0
    z=1-8*x*(1-x)*(1-v*v)/((1+x)**2*(1+x*v*v))
    assert 0<=z<=1
    return Q(isqrt(z.numerator*10**24//z.denominator),10**12)

def quarters41(c):
    a,b,d,e=c;m=(a+b)/2;n=(d+e)/2
    return [(a,m,d,n),(a,m,n,e),(m,b,d,n),(m,b,n,e)]

def prepare():
    groups,high,low,red,s0,slabs,a,_=prepare40()
    d=read('joint_refinement41.json');assert Q(d['target'])==T and not d['uncovered']
    parents=[]
    for i,coords in d['parents']:
        c=tuple(map(Q,coords));assert groups[i].count(c)==1
        groups[i].remove(c);parents.append(c)
    children=parse_cells(d['children']);verify_partition(parents,children,[])
    groups.append(children)
    full=[c for g in groups for c in g]+high+low+red
    partition(full,[]);slabs=closed_sweep(full)
    # In the high strip x=t^2<=9/400, the derivative of
    # x(1-x)/((1+x)^2(1+x*v^2)) has positive numerator.
    # The loss is also decreasing in v on [0,1]. Thus the maximum
    # is attained at the upper t and lower v corner.
    s0=min(high_floor41(c) for c in high)
    anti=read('antipodal41.json');assert key(anti)==(Q(0),Q(0))
    a=residual_lower41(anti)
    assert a>residual_lower41(read('joint_refinement30.json')['antipodal'])
    assert all(moment_bounds(z)[1]<=LOW41**2 for c in low for z in quarters41(c))
    h=a-parseval_constant()*(1-s0);assert h>=T
    return groups,high,low,red,s0,slabs,a,h

def certify():
    assert __debug__
    groups,high,low,red,s0,slabs,a,h=prepare()
    records=records36();records.update({key(r):r for r in read('joint_refinement38.json')['records']})
    records.update({key(r):r for r in read('joint_refinement39.json')['records']})
    records.update({key(r):r for r in read('joint_refinement40.json')['records']})
    d=read('joint_refinement41.json');extra={key(r):r for r in d['records']}
    assert len(extra)==len(d['records']) and not set(extra)&set(records)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    missing=set(keys)-set(records);assert set(extra)<=missing
    assert all(k[0]==0 or k[1]==1 for k in missing-set(extra));records.update(extra)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW41);assert lo>=T
    replay=[k for k in keys if k in records]
    with ProcessPoolExecutor(max_workers=4) as pool:
        raw=dict(zip(replay,pool.map(residual_lower41,(records[k] for k in replay),chunksize=8)))
    C39=parseval_constant()
    vals={k:max(endpoint_lower(k,raw[k],a),a-C39*(1-point_s(k))) if k in raw else a for k in keys}
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/ResidualMoment41.lean').read_text()
    assert lean_list(groups).replace('lpCells30','lpCells41') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and f'({LOW41} : ℝ)^2' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'rational_dual_checks':len(replay),'new_corner_duals':len(extra),'new_lp_cells':len(groups[-1]),'bisected_parents':len(d['parents']),'parseval_corner_improvements':sum(vals[k]>endpoint_lower(k,raw[k],a) for k in raw),'parseval_constant':str(C39),'high_moment_floor':str(s0),'high_moment_lower':float(h),'antipodal_lower':float(a),'low_moment_lower':float(lo),'low_moment_cap':str(LOW41),'low_subcells':4*len(low),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
