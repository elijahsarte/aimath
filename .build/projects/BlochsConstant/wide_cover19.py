"""Verify the entire angular partition and exact rational duals for certified cells."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
import json
from adaptive_cover19 import TARGET, cell_bound, corners
from fast_dual19 import point_lower
ROOT=Path(__file__).resolve().parent

def parse_cells(raw):
    out=[tuple(map(Q,c)) for c in raw]
    assert len(out)==len(set(out))
    for a,b,c,d in out:assert 0<=a<b<=Q(3,5) and 0<=c<d<=1
    return out

def area(cells):return sum((b-a)*(d-c) for a,b,c,d in cells)

def partition(cells,uncovered):
    all_cells=cells+uncovered
    for (a,b,c,d),(e,f,g,h) in combinations(all_cells,2):
        assert max(a,e)>=min(b,f) or max(c,g)>=min(d,h),'overlapping cell interiors'
    assert area(all_cells)==Q(3,5),'incomplete rectangle partition'

def lean_cell(cell):
    return '('+', '.join(str(x) for x in cell)+')'

def certify(data=None):
    assert __debug__
    if data is None:data=json.loads((ROOT/'joint_wide19.json').read_text())
    assert Q(data['target'])==TARGET
    cells=parse_cells(data['cells']);uncovered=parse_cells(data['uncovered']);partition(cells,uncovered)
    values={}
    for r in data['records']:
        k=Q(r['t']),Q(r['v']);assert k not in values
        values[k]=point_lower(r)
    assert set(values)=={key for cell in cells for key in corners(cell)}
    lows=[cell_bound(cell,values) for cell in cells]
    assert all(l>=TARGET for l in lows)
    text=(ROOT/'BlochFresh/JointCover19.lean').read_text()
    expected='def wideCells19 : List (ℝ × ℝ × ℝ × ℝ) := [\n  '+',\n  '.join(map(lean_cell,cells))+'\n]'
    assert expected in text and '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    assert (4*(TARGET-Q(1549,100000)))**2>3
    return {'certified_cells':len(cells),'uncovered_cells':len(uncovered),'verified_duals':len(values),'exact_covered_area':str(area(cells)),'exact_total_area':'3/5','coverage_fraction':str(area(cells)/Q(3,5)), 'minimum_cell_lower':float(min(lows)), 'witness':str(TARGET)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
