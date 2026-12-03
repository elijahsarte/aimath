"""Exact Parseval odd-moment improvement and bisection replay."""
from cover38 import *
from cover38 import prepare as prepare38
from math import isqrt
from radial17 import upper_sqrt
import joint18 as j
T=Q('.44851504')
RHO=Q(21,25)

def parseval_constant():
    # Parseval: sum |a_k|² rho^(2k) <= (1-rho²)^(-2)-1.
    # Cauchy weights for k=2m+1: m R^(2m+2)/(2 rho^(2m+1)).
    y=R**4/RHO**4
    assert 0<y<1 and RHO<1
    sq=R**4/(4*RHO**2)*y*(1+y)/(1-y)**3
    cap=1/(1-RHO**2)**2-1
    z=upper_sqrt(sq*cap)
    assert z*z>=sq*cap and z<odd_constant36()
    return z

def point_s(k):
    u,p=j.triple(*k)
    x=sum(w*(x*x-y*y) for (x,y),w in zip(u,p))
    y=sum(w*2*x*y for (x,y),w in zip(u,p))
    z=x*x+y*y;assert 0<=z<=1
    return Q(isqrt(z.numerator*10**24//z.denominator),10**12)

def prepare():
    groups,high,low,red,s0,slabs,a,_=prepare38()
    d=read('joint_refinement39.json');assert Q(d['target'])==T
    parents=[]
    for i,coords in d['parents']:
        c=tuple(map(Q,coords));assert groups[i].count(c)==1
        groups[i].remove(c);parents.append(c)
    children=parse_cells(d['children']);verify_partition(parents,children,[])
    groups.append(children)
    full=[c for g in groups for c in g]+high+low+red
    partition(full,[]);slabs=closed_sweep(full)
    h=a-parseval_constant()*(1-s0);assert h>=T
    return groups,high,low,red,s0,slabs,a,h

def certify():
    assert __debug__
    groups,high,low,red,s0,slabs,a,h=prepare()
    records=records36();records.update({key(r):r for r in read('joint_refinement38.json')['records']})
    d=read('joint_refinement39.json');extra={key(r):r for r in d['records']}
    assert len(extra)==len(d['records']) and not set(extra)&set(records)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    missing=set(keys)-set(records);assert set(extra)<=missing
    assert all(k[0]==0 or k[1]==1 for k in missing-set(extra));records.update(extra)
    planes=[]
    for p in read('affine_envelope22.json'):
        z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
    constants([planes[7]]);lo=band_check(planes,Q(1),CAP,LOW_CAP);assert lo>=T
    replay=[k for k in keys if k in records]
    with ProcessPoolExecutor(max_workers=4) as pool:
        raw=dict(zip(replay,pool.map(modulus_lower,(records[k] for k in replay),chunksize=8)))
    C39=parseval_constant()
    vals={k:max(endpoint_lower(k,raw[k],a),a-C39*(1-point_s(k))) if k in raw else a for k in keys}
    mins=[]
    for i,g in enumerate(groups):
        fun=original if i<2 else curved if i<7 else rotated
        if g:
            v=min(fun(c,vals) for c in g);assert v>=T,(i,float(v));mins.append(float(v))
    src=(ROOT/'BlochFresh/ParsevalCover39.lean').read_text()
    assert lean_list(groups).replace('lpCells30','lpCells39') in src
    assert f'({s0} : ℝ)^2' in src and f'({T} : ℝ) ≤ jointProjection18' in src and '(5629/10000 : ℝ)^2' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'all_corner_checks':len(keys),'rational_dual_checks':len(replay),'new_corner_duals':len(extra),'new_lp_cells':len(groups[-1]),'bisected_parents':len(d['parents']),'parseval_corner_improvements':sum(vals[k]>endpoint_lower(k,raw[k],a) for k in raw),'parseval_constant':str(C39),'high_moment_lower':float(h),'antipodal_lower':float(a),'low_moment_lower':float(lo),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
