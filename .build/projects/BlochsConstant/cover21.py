"""Exact extension of the revision-20 cover, plus analytic moment bands.
The old data is immutable; only new duals and new cells are stored here.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
from angular20 import cell_lower,redundant
from adaptive_cover19 import corners,TARGET,split
from wide_cover19 import parse_cells,partition,area
from fast_dual21 import point_lower
from moment21 import SHI,SLO
ROOT=Path(__file__).resolve().parent

def moment_bounds(c):
    a,b,d,e=c
    assert 0<=a<b<=Q(3,5) and 0<=d<e<=1
    lo=8*a*a*(1-b*b)*(1-e*e)/((1+b*b)**2*(1+b*b*e*e))
    hi=8*b*b*(1-a*a)*(1-d*d)/((1+a*a)**2*(1+a*a*d*d))
    return 1-hi,1-lo

def moment_cell(c):
    lo,hi=moment_bounds(c)
    return hi<=SLO**2 or lo>=SHI**2

def split_at(c,axis,x):
    a,b,d,e=c
    if axis==0 and a<x<b:return [(a,x,d,e),(x,b,d,e)]
    if axis==1 and d<x<e:return [(a,b,d,x),(a,b,x,e)]
    return [c]

def classify_moments(cells):
    todo=[z for c in cells for y in split_at(c,0,Q(1,250)) for z in split_at(y,1,Q(99999,100000))]
    ok=[];bad=[];red=[]
    def visit(c,depth):
        if redundant(c):red.append(c);return
        if moment_cell(c):ok.append(c);return
        lo,hi=moment_bounds(c)
        if depth and (lo<=SLO**2 or hi>=SHI**2):
            for z in split(c):visit(z,depth-1)
        else:bad.append(c)
    for c in todo:visit(c,3)
    assert area(ok)+area(bad)+area(red)==area(cells)
    return ok,bad,red

def certify(data=None):
    assert __debug__
    old=json.loads((ROOT/'joint_canonical20.json').read_text());d=data if data is not None else json.loads((ROOT/'joint_extension21.json').read_text())
    assert Q(d['target'])==TARGET
    orig=parse_cells(old['cells']);new=parse_cells(d['cells']);red=parse_cells(d['redundant']);bad=parse_cells(d['uncovered'])
    partition(orig+new,red+bad);assert set(parse_cells(old['redundant']))<=set(red)
    assert all(redundant(c) for c in red)
    records={(Q(r['t']),Q(r['v'])):r for r in old['records']};assert len(records)==len(old['records'])
    extra={(Q(r['t']),Q(r['v'])):r for r in d['records']};assert len(extra)==len(d['records']) and not set(extra)&set(records)
    keys={k for c in new for k in corners(c)};assert set(extra)==keys-set(records)
    records.update(extra);vals={k:point_lower(records[k]) for k in keys}
    lows=[cell_lower(c,vals) for c in new];assert lows and min(lows)>=TARGET
    # Link the new LP cells to their actual Lean list; keep numerical and analytic regions distinct.
    body=',\n  '.join('('+', '.join(map(str,c))+')' for c in new)
    text=(ROOT/'BlochFresh/CoverExtension21.lean').read_text()
    assert 'def extensionCells21 : List (ℝ × ℝ × ℝ × ℝ) := [\n  '+body+'\n]' in text
    assert '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    mom,rem,r2=classify_moments(bad);partition(orig+new+mom,red+r2+rem)
    total=Q(3,5);lp=area(orig+new)/total;ma=area(mom)/total;rd=area(red+r2)/total
    return {'new_cells':len(new),'new_duals':len(extra),'checked_corners':len(keys),'new_minimum':float(min(lows)),
        'lp_cells':len(orig+new),'lp_fraction':str(lp),'moment_cells':len(mom),'moment_fraction':str(ma),
        'redundant_cells':len(red+r2),'redundant_fraction':str(rd),'resolved_fraction':str(lp+ma+rd),
        'remaining_cells':len(rem),'remaining_fraction':str(area(rem)/total)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
