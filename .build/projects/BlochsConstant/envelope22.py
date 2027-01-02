"""Independent rational check of the finite affine envelope and its coverage.
Discovery numbers are never used as bounds. Requires assertions enabled.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from moment21 import affine,qmin,CAP,TARGET
from cover21 import moment_bounds,classify_moments
from wide_cover19 import parse_cells,partition,area
from adaptive_cover19 import split
from angular20 import redundant
ROOT=Path(__file__).resolve().parent
M=Q(563,1000)
BOXES=[('0.91','3.2888'),('0.92','3.16'),('0.94','2.88'),('0.95','2.76'),('0.96','2.65'),('0.97','2.50'),('0.98','2.31'),('0.99','2.12'),('1','1.70')]

def envelope(planes,a,b,A,C):
    return max(qmin(e,p*A,c,C,a,b) for e,p,c in planes)

def band_check(planes,A,C,stop):
    assert 0<stop<=1 and 0<A<=1 and 0<C<=CAP
    n=1000
    bounds=[envelope(planes,Q(i,n),min(Q(i+1,n),stop),A,C) for i in range((stop*n).__ceil__())]
    ans=min(bounds);assert ans>=TARGET,(str(A),str(C),float(ans));return ans

def classify_new(cells):
    yes=[];no=[];red=[]
    def visit(c,n):
        if redundant(c):red.append(c);return
        lo,hi=moment_bounds(c)
        if hi<=M*M:yes.append(c);return
        if n and lo<=M*M:
            for child in split(c):visit(child,n-1)
        else:no.append(c)
    for c in cells:visit(c,4)
    assert area(yes)+area(no)+area(red)==area(cells)
    return yes,no,red

def certify(data=None):
    assert __debug__
    if data is None:data=json.loads((ROOT/'affine_envelope22.json').read_text())
    assert len(data)==15
    planes=[]
    for z in data:
        e,p,c=(Q(z[k]) for k in ('e','p','c'));assert p>0 and c>0
        affine(z['rows'],e,p,c);planes.append((e,p,c))
    ml=band_check(planes,Q(1),CAP,M)
    boxes=[(a,c,band_check(planes,Q(a),Q(c),Q(1))) for a,c in BOXES]
    old=json.loads((ROOT/'joint_canonical20.json').read_text());ext=json.loads((ROOT/'joint_extension21.json').read_text())
    lp=parse_cells(old['cells'])+parse_cells(ext['cells']);red=parse_cells(ext['redundant']);pending=parse_cells(ext['uncovered'])
    mom,rem,r2=classify_moments(pending);new,rem,r3=classify_new(rem)
    partition(lp+mom+new,red+r2+r3+rem)
    total=Q(3,5);resolved=area(lp+mom+new+red+r2+r3)/total
    text=(ROOT/'BlochFresh/Envelope22.lean').read_text()
    body=' ∨\n  '.join(f'coeffBox22 f ({a}) ({c})' for a,c in BOXES)
    assert 'def coefficientEnvelope22 (f : ℂ → ℂ) : Prop :=\n  '+body in text
    assert 'momentSquare21 t v ≤ (563/1000 : ℝ)^2' in text
    assert '(448503/1000000 : ℝ) ≤ jointProjection18' in text
    return {'planes':len(planes),'moment_cap':str(M),'moment_min':float(ml),'coefficient_boxes':[{'a2':a,'a3':c,'minimum':float(x)} for a,c,x in boxes],'new_moment_cells':len(new),'new_moment_fraction':str(area(new)/total),'remaining_cells':len(rem),'remaining_fraction':str(area(rem)/total),'resolved_fraction':str(resolved),'lp_fraction':str(area(lp)/total),'moment_fraction':str(area(mom+new)/total),'redundant_fraction':str(area(red+r2+r3)/total)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
