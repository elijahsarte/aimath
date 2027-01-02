"""Exact complete replay at .448510, including the antipodal odd-moment bound."""
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
from cover29 import prepare as prepare29, s_floor, read, closed_sweep, original, curved, rotated, partition, verify_partition, merge_cells, redundant, moment_bounds, band_check, M, affine, CAP, constants, corners, parse_cells, ROOT, key
from search28 import frontier
from fast_dual21 import point_lower
from radial17 import R
import json
T=Q(44851,100000)

def odd_constant():
    # k=2m+1, m>=1: |nu_k|<=m(m+1)(1-|nu_2|).
    # |a_k|/(k+1)<=17/10, and sum m(m+1)x^m=2x/(1-x)^3.
    x=R*R
    return Q(17,10)*x*2*x/(1-x)**3

def prepare(data=None):
    d=read('joint_refinement30.json') if data is None else data
    assert Q(d['target'])==T and not d['uncovered']
    groups,high,low,red,_,_=prepare29()
    keep=[parse_cells(g) for g in d['keep']];assert len(keep)==len(groups)
    assert all(set(k)<=set(g) for k,g in zip(keep,groups))
    parents=[c for k,g in zip(keep,groups) for c in g if c not in set(k)]+high
    assert set(parents)==set(parse_cells(d['parents']))
    new=parse_cells(d['cells']);band=parse_cells(d['band']);verify_partition(parents,new,band)
    keep.append(new)
    full=[c for g in keep for c in g]+band+low+red;partition(full,[]);slabs=closed_sweep(full)
    assert all(redundant(c) for c in red) and all(moment_bounds(c)[1]<=M*M for c in low)
    s0=min(map(s_floor,band));anti=d['antipodal'];assert key(anti)==(Q(0),Q(0))
    # At t=0 both positive atoms coincide and their combined weight is 1/2;
    # the negative atom is -1 with weight 1/2. Hence this certifies the even
    # radial projection at every unit direction for every BlochNormalized f.
    a=point_lower(anti);h=a-odd_constant()*(1-s0);assert h>=T
    return keep,band,low,red,s0,slabs,a,h

def lean_list(groups):
    cs=merge_cells([c for g in groups for c in g]);parts=[];names=[]
    for i in range(0,len(cs),40):
        name=f'lpCells30Part{i//40}';names.append(name);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in cs[i:i+40]);parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
    parts.append('def lpCells30 : List (ℝ × ℝ × ℝ × ℝ) := '+' ++ '.join(names));return '\n\n'.join(parts)

def certify(data=None):
    assert __debug__
    d=read('joint_refinement30.json') if data is None else data
    groups,high,low,red,s0,slabs,a,h=prepare(d)
    records,_=frontier();records+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']
    old={key(r):r for r in records};assert len(old)==len(records)
    extra={key(r):r for r in d['records']};assert len(extra)==len(d['records']) and not set(extra)&set(old)
    keys=sorted({k for g in groups for c in g for k in corners(c)})
    assert set(extra)==set(keys)-set(old);old.update(extra)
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
    src=(ROOT/'BlochFresh/OddMomentCover30.lean').read_text();assert lean_list(groups) in src
    assert f'({s0} : ℝ)^2' in src and '(44851/100000 : ℝ) ≤ jointProjection18' in src
    return {'target':str(T),'group_minima':mins,'lp_cells':sum(map(len,groups)),'new_lp_cells':len(groups[-1]),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'new_corner_duals':len(extra),'all_corner_checks':len(vals),'antipodal_lower':float(a),'odd_constant':float(odd_constant()),'high_moment_floor':str(s0),'high_moment_lower':float(h),'remaining_cells':0,'merged_lp_cells':len(merge_cells([c for g in groups for c in g]))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
