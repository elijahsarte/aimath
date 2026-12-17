"""OpenAI Codex. Interpolation with a smaller first angular derivative cap."""
from inverse_slope_disks import verify as slope, THIRTEEN
from inverse_projection import bounds,P0
from inverse_second import bound
from inverse_next import LEVEL,angular_rim
from inverse_bisect import WIDTH,Q,band,tiles,in_strip,included
from inverse_lowline import check as narrow
from inverse_rim import records,R,point_lower52
from moving import I,J,interval_lower,corners
from functools import lru_cache
from radius_cover47 import cell_lower
from bisect import bisect_left


P1=Q('.40819')

@lru_cache(None)
def cap(cell,axis):
    a,b,d,e=cell
    assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1 and axis in (0,1)
    t=J(I(a,b),int(axis==0))
    v=J(I(d,e),int(axis==1))
    x=t*t
    w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
    w2=(1+x)*(1-v)/(4*(1-x*v))
    w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
    if axis==0:
        g2=-4/(1+x)
        g3=2*(v-1)*(1-x*v)/((1+x*v*v)*(1+x))
    else:
        g2=J(0)
        g3=2*t/(1+x*v*v)
    estimates=[]
    rows=((w1,J(0)),(w2,g2),(w3,g3))
    for base in (J(0),g2,g3,w2*g2+w3*g3,g3/2,g2/2):
        total=0
        for w,g in rows:
            h=g-base
            total+=P0*w.dd.mag()+P1*(2*w.d*h.x+w.x*h.d).mag()
            total+=max(Q(0),w.x.b)*Q('1.769')*h.x.mag()**2
        estimates.append(total)
    return min(estimates)


def floor(c,prices):
    a,b,d,e=c
    x,y,z,w=[prices[k] for k in corners(c)]
    lo=interval_lower(x,z,cap((a,b,d,d),0),b-a)
    hi=interval_lower(y,w,cap((a,b,e,e),0),b-a)
    vt=interval_lower(lo,hi,cap(c,1),e-d)
    if vt>=LEVEL:
        return vt
    lo=interval_lower(x,y,cap((a,a,d,e),1),e-d)
    hi=interval_lower(z,w,cap((b,b,d,e),1),e-d)
    return max(vt,interval_lower(lo,hi,cap(c,0),b-a))


def bridge(k,p,axis):
    line=sorted(q for q in p if q[1-axis]==k[1-axis])
    n=bisect_left(line,k)
    h=k[axis]
    v=p[k]
    for a in line[max(0,n-3):n]:
        for b in line[n+1:n+4]:
            if max(p[a],p[b])<=v:
                continue
            x,y=a[axis],b[axis]
            assert x<h<y
            est=((h-x)*p[b]+(y-h)*p[a])/(y-x)
            if est>v:
                m=cap((a[0],b[0],a[1],b[1]),axis)
                v=max(v,est-m*(h-x)*(y-h)/2)
    return v


def explore():
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769') and LEVEL<=band()
    angular_rim()
    rectangles=[(WIDTH,Q(17,40),Q('.95'),Q(1)),narrow(LEVEL)]
    cells=sorted(tiles())
    focus=[c for c in cells if c[1]>WIDTH and not included(c,rectangles)]
    assert len(set(cells))==len(cells)==1512 and not any(map(in_strip,focus))
    nodes=sorted({k for c in focus for k in corners(c)})
    plain,_=records()
    assert all((Q(r["t"]),Q(r["v"]))==k for k,r in plain.items())
    prices={}
    for k in nodes:
        t,v=k
        prices[k]=LEVEL if v==1 else (point_lower52(plain[k],R) if k in plain else Q(-1))
    print('focus',len(focus),len(nodes),flush=True)
    weak=[c for c in focus if cell_lower(c,prices)<LEVEL and floor(c,prices)<LEVEL]
    for _ in range(2):
        print('before bridges',len(weak),flush=True)
        for k in sorted({k for c in weak for k in corners(c)}):
            prices[k]=max(bridge(k,prices,axis) for axis in (0,1))
        weak=[c for c in weak if floor(c,prices)<LEVEL]
    print('weak',len(weak),flush=True)
    for c in weak:
        print(*map(str,c),flush=True)
    return weak


if __name__=='__main__':
    explore()
