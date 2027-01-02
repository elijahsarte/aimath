"""Replay final leaves and check full closed rectangular coverage by an exact sweep."""
from fractions import Fraction as Q
from search28 import frontier,key,ROOT,TARGET
from cover27 import verify_partition
from curvature23 import constants
from rotated28 import cell_lower,curvature
from fast_dual21 import point_lower
from adaptive_cover19 import corners
from angular20 import merge_cells,redundant
from wide_cover19 import parse_cells,area,partition
from moment21 import affine
from cover21 import classify_moments,moment_cell,moment_bounds
from envelope22 import classify_new,M
import json

def read(name):return json.loads((ROOT/name).read_text())

def closed_sweep(cells):
    # Each adjacent pair of t endpoints defines a closed slab. All covering
    # rectangles in that slab contain both endpoints, not merely its interior.
    xs=sorted({Q(0),Q(3,5)}|{x for a,b,c,d in cells for x in (a,b)})
    assert xs[0]==0 and xs[-1]==Q(3,5)
    for a,b in zip(xs,xs[1:]):
        intervals=sorted((c,d) for l,r,c,d in cells if l<=a and b<=r)
        end=Q(0)
        for c,d in intervals:
            assert c<=end,'uncovered closed slab'
            end=max(end,d)
        assert end==1,'uncovered upper edge'
    return len(xs)-1

def all_cells(final):
    old=read('joint_canonical20.json'); ext=read('joint_extension21.json')
    cells=parse_cells(old['cells'])+parse_cells(ext['cells'])
    red=parse_cells(ext['redundant']); mom,rem,r2=classify_moments(parse_cells(ext['uncovered']))
    band,rem,r3=classify_new(rem);red+=r2+r3
    assert all(redundant(c) for c in red)
    assert all(moment_cell(c) for c in mom)
    assert all(moment_bounds(c)[1]<=M*M for c in band)
    for n in range(23,28):
        d=read(f'joint_extension{n}.json'); c=parse_cells(d['cells']);cells+=c
        if n<=24:
            assert set(c)<=set(rem);rem=[z for z in rem if z not in set(c)]
        else:
            pending=parse_cells(d['uncovered']);verify_partition(rem,c,pending);rem=pending
    verify_partition(rem,final,[])
    full=cells+final+red+mom+band
    # Nonoverlap + area is a second independent check; sweep includes boundary.
    partition(full,[])
    return {'closed_slabs':closed_sweep(full),'full_cells':len(full),'redundant_cells':len(red),'moment_cells':len(mom)+len(band),'lp_cells':len(cells)+len(final)}

def lean_list(cells):
    merged=merge_cells(cells);parts=[];names=[]
    for i in range(0,len(merged),40):
        name=f'extensionCells28Part{i//40}';names.append(name);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged[i:i+40]);parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
    parts.append('def extensionCells28 : List (ℝ × ℝ × ℝ × ℝ) := '+' ++ '.join(names))
    return '\n\n'.join(parts)

def certify(data=None):
    assert __debug__
    plane=read('affine_envelope22.json')[7];coeff=tuple(Q(plane[k]) for k in ('e','p','c'));affine(plane['rows'],*coeff);constants([coeff])
    records,parents=frontier();old={key(r):r for r in records};assert len(old)==len(records)
    d=read('joint_extension28.json') if data is None else data
    assert Q(d['target'])==TARGET and not d['uncovered']
    cells=parse_cells(d['cells']);verify_partition(parents,cells,[])
    new={key(r):r for r in d['records']};assert len(new)==len(d['records']) and not set(new)&set(old)
    keys={k for c in cells for k in corners(c)};assert set(new)==keys-set(old)
    old.update(new);values={k:point_lower(old[k]) for k in keys};low=min(cell_lower(c,values) for c in cells);assert low>=TARGET
    text=(ROOT/'BlochFresh/CompleteCover28.lean').read_text();assert lean_list(cells) in text
    assert '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    assert 'canonicalCovered20 t v ∨ extensionCovered21 t v ∨ momentRegion21 t v ∨' in text
    assert 'extensionCovered27 t v ∨ extensionCovered28 t v' in text
    # The rotated curve is exactly constant in t at v=1, and the exact
    # interval enclosure must give a zero second derivative there.
    assert curvature((Q(1,4),Q(2,5),Q(1),Q(1)),0)==0
    return {**all_cells(cells),'new_cells':len(cells),'subdivided_certified_cells':sum(c not in parents for c in cells),'new_duals':len(new),'checked_corners':len(keys),'merged_cells':len(merge_cells(cells)),'minimum_cell_lower':float(low),'remaining_cells':0,'remaining_fraction':'0','resolved_fraction':'1','witness':str(TARGET)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
