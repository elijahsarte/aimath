"""Exact stronger global replay; refine only the tight high-moment cells."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
from cover28 import read,closed_sweep
from cover27 import verify_partition
from search28 import frontier,key
from cover21 import classify_moments,moment_bounds
from envelope22 import classify_new,band_check,M
from moment21 import affine,qmin,CAP,E,P,C
from curvature23 import constants,cell_lower as curved
from angular20 import cell_lower as original,merge_cells,redundant
from rotated28 import cell_lower as rotated
from fast_dual21 import point_lower
from adaptive_cover19 import corners
from wide_cover19 import parse_cells,partition
ROOT=Path(__file__).resolve().parent
T=Q('0.4485055')
def s_floor(c):
 lo,_=moment_bounds(c);assert lo>=0
 return Q(isqrt(lo.numerator*10**24//lo.denominator),10**12)
def band(c):return qmin(E,P,C,CAP,s_floor(c),Q(1))
def prepare():
 d=read('joint_extension21.json');mom,rem,r2=classify_moments(parse_cells(d['uncovered']));low,rem,r3=classify_new(rem)
 red=parse_cells(d['redundant'])+r2+r3
 parents=[c for c in mom if band(c)<T];rest=[c for c in mom if c not in parents]
 groups=[parse_cells(read('joint_canonical20.json')['cells']),parse_cells(d['cells'])]
 for n in range(23,29):groups.append(parse_cells(read(f'joint_extension{n}.json')['cells']))
 extra=read('joint_refinement29.json');new=parse_cells(extra['cells']);high=rest+parse_cells(extra['band'])
 verify_partition(parents,new,parse_cells(extra['band']));groups.append(new)
 full=[c for g in groups for c in g]+low+high+red;partition(full,[]);slabs=closed_sweep(full)
 assert all(redundant(c) for c in red);assert all(moment_bounds(c)[1]<=M*M for c in low)
 s0=min(map(s_floor,high));assert qmin(E,P,C,CAP,s0,Q(1))>=T
 return groups,high,low,red,s0,slabs

def lean_list(groups):
 cs=merge_cells([c for g in groups for c in g]);parts=[];names=[]
 for i in range(0,len(cs),40):
  name=f'lpCells29Part{i//40}';names.append(name);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in cs[i:i+40]);parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
 parts.append('def lpCells29 : List (ℝ × ℝ × ℝ × ℝ) := '+' ++ '.join(names));return '\n\n'.join(parts)

def certify():
 assert __debug__
 groups,high,low,red,s0,slabs=prepare();records,_=frontier();records+=read('joint_extension28.json')['records'];d=read('joint_refinement29.json');new=d['records'];old={key(r):r for r in records};extra={key(r):r for r in new};assert len(extra)==len(new) and not set(extra)&set(old);assert set(extra)=={k for c in groups[-1] for k in corners(c)}-set(old);old.update(extra)
 planes=[]
 for p in read('affine_envelope22.json'):
  z=tuple(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],*z);planes.append(z)
 constants([planes[7]]);affine(read('radial_dual17.json')['rows'],E,P,C)
 assert band_check(planes,Q(1),CAP,M)>=T
 # all rational bounds, using the same verified curvature for the original groups
 from concurrent.futures import ProcessPoolExecutor
 vals={};mins=[]
 keys=sorted({k for g in groups for c in g for k in corners(c)})
 with ProcessPoolExecutor(max_workers=4) as pool:
  vals=dict(zip(keys,pool.map(point_lower,(old[k] for k in keys),chunksize=8)))
 for i,g in enumerate(groups):
  for k in {k for c in g for k in corners(c)}:
   if k not in vals:vals[k]=point_lower(old[k])
  fun=original if i<2 else curved if i<7 else rotated
  a=min(fun(c,vals) for c in g);assert a>=T,(i,float(a));mins.append(a)
 src=(ROOT/'BlochFresh/StrongerCover29.lean').read_text();assert lean_list(groups) in src;assert f'({s0} : ℝ)^2' in src;assert '(897011/2000000 : ℝ) ≤ jointProjection18' in src
 return {'target':str(T),'group_minima':list(map(float,mins)),'new_lp_cells':len(groups[-1]),'new_duals':len(extra),'all_corner_checks':len(vals),'high_moment_floor':str(s0),'high_moment_lower':float(qmin(E,P,C,CAP,s0,Q(1))),'lp_cells':sum(map(len,groups)),'merged_lp_cells':len(merge_cells([c for g in groups for c in g])),'high_cells':len(high),'low_cells':len(low),'redundant_cells':len(red),'closed_slabs':slabs,'remaining_cells':0}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
