"""Independent exact replay of revision 20's three-way angular partition."""
from fractions import Fraction as Q
from pathlib import Path
import json
from angular20 import cell_lower, redundant, merge_cells, lean_list
from adaptive_cover19 import corners,TARGET
from wide_cover19 import parse_cells,partition,area
from fast_dual19 import point_lower
ROOT=Path(__file__).resolve().parent

def certify(data=None):
    assert __debug__
    if data is None:data=json.loads((ROOT/'joint_canonical20.json').read_text())
    assert Q(data['target'])==TARGET
    cells=parse_cells(data['cells']);red=parse_cells(data['redundant']);bad=parse_cells(data['uncovered'])
    partition(cells,red+bad)
    assert all(redundant(c) for c in red), 'canonical domain cut is invalid'
    old=json.loads((ROOT/'joint_wide19.json').read_text())
    assert set(parse_cells(old['cells']))<=set(cells), 'previous certificates not preserved'
    vals={}
    for r in data['records']:
        k=Q(r['t']),Q(r['v']);assert k not in vals
        vals[k]=point_lower(r)
    assert set(vals)=={k for c in cells for k in corners(c)}
    lows=[cell_lower(c,vals) for c in cells]
    assert all(x>=TARGET for x in lows)
    merged=merge_cells(cells);partition(merged,red+bad)
    assert area(merged)==area(cells)
    text=(ROOT/'BlochFresh/CanonicalCover20.lean').read_text()
    assert lean_list(cells) in text and '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    total=Q(3,5)
    return {'certified_cells':len(cells),'redundant_cells':len(red),'uncovered_cells':len(bad),
        'verified_duals':len(vals),'merged_cells':len(merged),
        'certified_fraction':str(area(cells)/total),'redundant_fraction':str(area(red)/total),
        'resolved_fraction':str((area(cells)+area(red))/total),'remaining_fraction':str(area(bad)/total),
        'minimum_cell_lower':float(min(lows)),'witness':str(TARGET)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
