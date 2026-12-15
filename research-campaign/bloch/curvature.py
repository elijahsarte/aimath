"""One-sided angular curvature using the order-two Schwarz lemma."""
from functools import lru_cache
from hybrid import Q, R
from radius_cover47 import J, I, P0, P1, corners, interval_lower, constants


def sharp_cap():
    assert __debug__ and R == Q('.59') and P0 == Q('.135')
    b=Q(829,1000)
    a=1-b*b
    t=R/b
    v=a*t*t
    c=t/(1-t*t)
    assert 0<t<1 and 0<v<1 and 2*c>3*v
    # The derivative of (c+r+(v-c)r²)/(1-vr)² has numerator
    # (1+2cv)−(2c−3v)r after division by (1-vr)³.
    r=(1+2*c*v)/(2*c-3*v)
    assert 0<r<1
    cap = P0+(R-Q('.55'))+R*(1-a*a)*t*t/a*(c+r+(v-c)*r*r)/(1-v*r)**2
    assert cap < Q('1.838257')
    return cap


@lru_cache(maxsize=30000)
def curvature(cell, axis):
    a,b,d,e=cell
    assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1
    t=J(I(a,b),int(axis==0))
    v=J(I(d,e),int(axis==1))
    tt=t*t
    w1=J(Q(1,2))-(1-v)*(1-tt)/(4*(1+tt*v))
    w2=(1+tt)*(1-v)/(4*(1-tt*v))
    w3=J(Q(1,2))-tt*(1-v*v)/(2*(1-tt*tt*v*v))
    if axis==0:
        g2=-4/(1+tt)
        g3=2*(v-1)*(1-tt*v)/((1+tt*v*v)*(1+tt))
    else:
        g2=J(0)
        g3=2*t/(1+tt*v*v)
    out=[]
    for base in (J(0),g2,g3):
        total=0
        for w,g in ((w1,J(0)),(w2,g2),(w3,g3)):
            g=g-base
            total += P0*w.dd.mag()+2*P1*w.d.mag()*g.x.mag()
            total += max(Q(0),w.x.b)*(Q('1.838257')*g.x.mag()**2+P1*g.d.mag())
        out.append(total)
    return min(out)


def interpolate(c, p):
    # Direction of rotation must agree along the entire one-dimensional
    # interpolation. The four corner bounds hold for all common rotations.
    a,b,d,e=c
    x,y,z,w=[p[k] for k in corners(c)]
    lo=interval_lower(x,z,curvature((a,b,d,d),0),b-a)
    hi=interval_lower(y,w,curvature((a,b,e,e),0),b-a)
    vt=interval_lower(lo,hi,curvature(c,1),e-d)
    lo=interval_lower(x,y,curvature((a,a,d,e),1),e-d)
    hi=interval_lower(z,w,curvature((b,b,d,e),1),e-d)
    tv=interval_lower(lo,hi,curvature(c,0),b-a)
    return max(vt,tv)


if __name__ == '__main__':
    constants()
    print(float(sharp_cap()))
    from transfer_cells import price_points
    from hybrid import THRESHOLD
    from radius_cover47 import cell_lower
    cells, prices = price_points()
    adjusted={k:v+l*(Q('.44860164')-THRESHOLD) for k,(v,l) in prices.items()}
    old=[cell_lower(c, adjusted) for c in cells]
    new=[interpolate(c, adjusted) for c in cells]
    assert all(x>=y for x,y in zip(new,old))
    assert min(new)>Q('.44860013') and sum(x>y for x,y in zip(new,old))>=7
    print(float(min(old)), float(min(new)), sum(x>y for x,y in zip(new,old)))
