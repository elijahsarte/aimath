"""Exact shortest-gap reduction and endpoint-aware interpolation for angular coverage."""
from fractions import Fraction as Q
from joint_cover19 import curvature
from adaptive_cover19 import TARGET, corners

def canonical(t,v):
    assert 0<=t<=Q(3,5) and 0<=v<=1
    return (3-t*t)*t*t*v<=1-3*t*t

def redundant(cell):
    # x(3-x) is increasing for 0<=x<=9/25, and v is nonnegative.
    a,b,c,d=cell
    assert 0<=a<b<=Q(3,5) and 0<=c<d<=1
    return not canonical(a,c)

def interval_lower(l0,l1,M,width):
    assert M>=0 and width>=0
    k=M*width*width/2
    # Linear interpolant minus the sharp interpolation error
    # k*u*(1-u), 0<=u<=1. Compute the exact quadratic minimum.
    if k==0 or l1-l0>=k:return min(l0,l1)
    if l0-l1>=k:return l1
    return l0-(l1-l0-k)**2/(4*k)

def cell_lower(cell,points):
    a,b,c,d=cell; H,K=curvature(b)
    x,y,z,w=[points[k] for k in corners(cell)]
    vt=interval_lower(interval_lower(x,y,K,d-c),interval_lower(z,w,K,d-c),H,b-a)
    tv=interval_lower(interval_lower(x,z,H,b-a),interval_lower(y,w,H,b-a),K,d-c)
    return max(vt,tv)

def merge_cells(cells):
    """Merge only full matching edges; every step preserves the exact union."""
    cs=sorted(cells)
    while True:
        n=len(cs)
        for axis in (0,1):
            groups={}
            for a,b,c,d in cs:
                key,seg=((c,d),(a,b)) if axis==0 else ((a,b),(c,d))
                groups.setdefault(key,[]).append(seg)
            out=[]
            for key,segs in sorted(groups.items()):
                joined=[]
                for lo,hi in sorted(segs):
                    if joined and joined[-1][1]==lo:joined[-1]=(joined[-1][0],hi)
                    else:joined.append((lo,hi))
                for lo,hi in joined:
                    out.append((lo,hi,*key) if axis==0 else (*key,lo,hi))
            cs=sorted(out)
        if len(cs)==n:return cs

def lean_list(cells):
    merged=merge_cells(cells)
    # Small chunks avoid deeply nested Lean list notation elaboration.
    parts=[];names=[]
    for i in range(0,len(merged),40):
        name=f'canonicalCells20Part{i//40}'
        names.append(name)
        body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged[i:i+40])
        parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
    parts.append('def canonicalCells20 : List (ℝ × ℝ × ℝ × ℝ) := '+ ' ++ '.join(names))
    return '\n\n'.join(parts)+'\n'
