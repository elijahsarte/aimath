"""Independent exact replay of revision-24 angular extension."""
from fractions import Fraction as Q
from discover24 import frontier, ROOT, TARGET
from curvature23 import cell_lower, constants
from fast_dual21 import point_lower
from adaptive_cover19 import corners
from angular20 import merge_cells
from wide_cover19 import parse_cells,area
from moment21 import affine
import json

def certify(data=None):
    assert __debug__
    plane=json.loads((ROOT/'affine_envelope22.json').read_text())[7]
    coeff=tuple(Q(plane[k]) for k in ('e','p','c'));affine(plane['rows'],*coeff);constants([coeff])
    records,pending=frontier();old={(Q(r['t']),Q(r['v'])):r for r in records}
    d=json.loads((ROOT/'joint_extension24.json').read_text()) if data is None else data
    assert Q(d['target'])==TARGET
    cells=parse_cells(d['cells']);assert cells and len(set(cells))==len(cells) and set(cells)<=set(pending)
    extra={(Q(r['t']),Q(r['v'])):r for r in d['records']};assert len(extra)==len(d['records']) and not set(extra)&set(old)
    keys={k for c in cells for k in corners(c)};assert set(extra)==keys-set(old)
    old.update(extra);points={k:point_lower(old[k]) for k in keys};low=min(cell_lower(c,points) for c in cells);assert low>=TARGET
    merged=merge_cells(cells);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged)
    text=(ROOT/'BlochFresh/Frontier24.lean').read_text();assert 'def extensionCells24 : List (ℝ × ℝ × ℝ × ℝ) := [\n  '+body+'\n]' in text
    assert '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    newarea=area(cells);resolved=1-(area(pending)-newarea)/Q(3,5)
    assert area([c for c in pending if c not in cells])+newarea==area(pending)
    return {'new_duals':len(extra),'checked_corners':len(keys),'new_cells':len(cells),'merged_cells':len(merged),'minimum_cell_lower':float(low),'resolved_fraction':str(resolved),'remaining_fraction':str(1-resolved),'new_fraction':str(newarea/Q(3,5)),'remaining_cells':len(pending)-len(cells)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
