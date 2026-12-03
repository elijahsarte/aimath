"""Exact corner certificates and quadratic interpolation of balanced measures.
All proof arithmetic uses fractions. LP discovery is separate.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import joint18 as j
ROOT=Path(__file__).resolve().parent
TARGET=Q(449,1000)
CORNER=Q(58,125) # .464
TGRID=[Q(i,40) for i in range(6,11)]
VGRID=[Q(i,20) for i in range(6)]

def curvature(tmax=Q(3,5)):
    # p_±=(1+t²)(1±v)/(4(1±t²v)), p3=1-p+-p-.
    # Each p± has first and second pure derivatives bounded as follows;
    # sum absolute derivatives of all three weights <=4 times these bounds.
    assert 0<=tmax<=Q(3,5)
    d=1-tmax*tmax
    wt=tmax/(2*d*d)
    wtt=(1+3*tmax*tmax)/(2*d**3)
    wv=1/(4*d*d)
    wvv=tmax*tmax/(2*d**3)
    # |P|<=M, |P'|<=2M; Cauchy's derivative bound for F' on |z|<=s.
    R=j.R; M=R/(1-R*R); s=(1+R)/2
    P2=R*R/((s-R)*(1-s*s))+2*M
    # theta_t<=2, theta_tt<=4t; theta_v<=2t, theta_vv<=4t^3.
    Ht=4*wtt*M+2*4*wt*2*M*2+4*P2+2*M*4*tmax
    Hv=4*wvv*M+2*4*wv*2*M*2*tmax+P2*(2*tmax)**2+2*M*4*tmax**3
    return Ht,Hv

def cell_lower(a,b,c,d,corners):
    assert 0<=a<b<=Q(3,5) and 0<=c<d<=1
    h,k=curvature(b)
    error=(h*(b-a)**2+k*(d-c)**2)/8
    return min(corners[(x,y)] for x in (a,b) for y in (c,d))-error

def certify(data=None):
    assert __debug__
    if data is None:data=json.loads((ROOT/'joint_corners19.json').read_text())
    assert Q(data['radius'])==j.R and data['degree']==j.N
    corners={}; vals=[]
    for r in data['records']:
        key=Q(r['t']),Q(r['v'])
        assert key not in corners and Q(r['halfwidth'])==0 and Q(r['witness'])==CORNER
        result=j.verify_one(r);vals.append(result['point_lower']);corners[key]=CORNER
    assert set(corners)=={(t,v) for t in TGRID for v in VGRID}
    lows=[cell_lower(a,b,c,d,corners) for a,b in zip(TGRID,TGRID[1:]) for c,d in zip(VGRID,VGRID[1:])]
    assert all(x>=TARGET for x in lows)
    text=(ROOT/'BlochFresh/JointCover19.lean').read_text()
    for s in ('3/20 ≤ t','t ≤ 1/4','|v| ≤ 1/4','449/1000'):
        assert s in text,s
    ht,hv=curvature(); assert ht<70 and hv<24
    area=(TGRID[-1]-TGRID[0])*(VGRID[-1]-VGRID[0]); old_area=sum(4*Q(h)**2 for _,_,h in j.BOXES)
    return {'corners':len(corners),'cells':len(lows),'min_point_lower':min(vals),'min_cell_lower':float(min(lows)), 'witness':str(TARGET),'positive_rectangle_area':str(area),'coverage_fraction_of_positive_domain':float(area/Q(3,5)), 'area_ratio_vs_sum_old_boxes':float(area/old_area),'global_curvature_bounds':[float(ht),float(hv)],'local_curvature_bounds':[float(x) for x in curvature(Q(1,4))]}

if __name__=='__main__': print(json.dumps(certify(),indent=2))
