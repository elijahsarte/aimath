"""Exact verification of the subdivided revision-27 frontier; no solver dependency."""
from fractions import Fraction as Q
from itertools import combinations
from search27 import frontier,key,ROOT,TARGET
from curvature23 import cell_lower,constants
from fast_dual21 import point_lower
from adaptive_cover19 import corners
from angular20 import merge_cells
from wide_cover19 import parse_cells,area
from moment21 import affine
import json

def verify_partition(parents,cells,uncovered):
    leaves=cells+uncovered
    assert len(leaves)==len(set(leaves))
    for a,b,c,d in leaves:
        assert sum(e<=a and b<=f and g<=c and d<=h for e,f,g,h in parents)==1,'leaf not contained in exactly one old frontier parent'
    for (a,b,c,d),(e,f,g,h) in combinations(leaves,2):
        assert max(a,e)>=min(b,f) or max(c,g)>=min(d,h),'overlapping leaves'
    assert area(leaves)==area(parents),'incomplete frontier partition'

def certify(data=None):
    assert __debug__
    plane=json.loads((ROOT/'affine_envelope22.json').read_text())[7];coeff=tuple(Q(plane[k]) for k in ('e','p','c'));affine(plane['rows'],*coeff);constants([coeff])
    records,parents=frontier();old={key(r):r for r in records};assert len(old)==len(records)
    d=json.loads((ROOT/'joint_extension27.json').read_text()) if data is None else data
    assert Q(d['target'])==TARGET
    cells=parse_cells(d['cells']);pending=parse_cells(d['uncovered']);assert cells
    verify_partition(parents,cells,pending)
    new={key(r):r for r in d['records']};assert len(new)==len(d['records']) and not set(new)&set(old)
    keys={k for c in cells for k in corners(c)};assert set(new)==keys-set(old)
    old.update(new);values={k:point_lower(old[k]) for k in keys};low=min(cell_lower(c,values) for c in cells);assert low>=TARGET
    merged=merge_cells(cells);parts=[];names=[]
    for i in range(0,len(merged),40):
        name=f'extensionCells27Part{i//40}';names.append(name);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged[i:i+40]);parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
    parts.append('def extensionCells27 : List (ℝ × ℝ × ℝ × ℝ) := '+' ++ '.join(names))
    text=(ROOT/'BlochFresh/Frontier27.lean').read_text();assert '\n\n'.join(parts) in text
    assert '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    assert '¬radialProductRegion27 f' in text
    remaining=area(pending)/Q(3,5)
    return {'new_cells':len(cells),'subdivided_certified_cells':sum(c not in parents for c in cells),'new_duals':len(new),'checked_corners':len(keys),'merged_cells':len(merged),'minimum_cell_lower':float(low),'remaining_cells':len(pending),'remaining_fraction':str(remaining),'resolved_fraction':str(1-remaining),'new_fraction':str(area(cells)/Q(3,5))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
