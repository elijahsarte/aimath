"""Verify the revision-23 extension, without SciPy or discovery output."""
from fractions import Fraction as Q
import json
from pathlib import Path
from search23 import load,TARGET
from curvature23 import constants,curvature,cell_lower
from joint_cover19 import curvature as old_curvature
from fast_dual21 import point_lower
from adaptive_cover19 import corners
from angular20 import merge_cells
from wide_cover19 import parse_cells,area
from moment21 import affine
ROOT=Path(__file__).resolve().parent

def certify(data=None):
    assert __debug__
    raw=json.loads((ROOT/'affine_envelope22.json').read_text());z=raw[7]
    plane=tuple(Q(z[k]) for k in ('e','p','c'));affine(z['rows'],*plane)
    stats=constants([plane]);records,pending=load();old={(Q(r['t']),Q(r['v'])):r for r in records}
    d=json.loads((ROOT/'joint_extension23.json').read_text()) if data is None else data
    assert Q(d['target'])==TARGET
    cells=parse_cells(d['cells']);assert len(cells)==len(set(cells)) and cells and set(cells)<=set(pending)
    extra={(Q(r['t']),Q(r['v'])):r for r in d['records']};assert len(extra)==len(d['records']) and not set(extra)&set(old)
    keys={k for c in cells for k in corners(c)};assert set(extra)==keys-set(old)
    old.update(extra);points={k:point_lower(old[k]) for k in keys};low=min(cell_lower(c,points) for c in cells);assert low>=TARGET
    merged=merge_cells(cells);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged)
    text=(ROOT/'BlochFresh/CurvatureCover23.lean').read_text();assert 'def extensionCells23 : List (ℝ × ℝ × ℝ × ℝ) := [\n  '+body+'\n]' in text
    assert '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    newarea=area(cells);oldresolved=1-area(pending)/Q(3,5);resolved=oldresolved+newarea/Q(3,5)
    assert area([c for c in pending if c not in cells])+newarea==area(pending)
    return {**stats,'new_duals':len(extra),'checked_corners':len(keys),'new_cells':len(cells),'merged_cells':len(merged),'minimum_cell_lower':float(low),'old_global_curvature':list(map(float,old_curvature())), 'new_global_curvature':list(map(float,curvature(Q(3,5)))),'resolved_fraction':str(resolved),'remaining_fraction':str(1-resolved),'new_fraction':str(newarea/Q(3,5))}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
