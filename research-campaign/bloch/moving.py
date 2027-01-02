"""Bound both derivatives after a moving common rotation."""
from curvature import J, I, Q, P0, P1, constants, sharp_cap, interval_lower, corners, interpolate, curvature
from functools import lru_cache

@lru_cache(maxsize=30000)
def envelope(cell, axis):
    a,b,d,e=cell
    assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1 and axis in (0,1)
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
    out=[curvature(cell,axis)]
    rows=((w1,J(0)),(w2,g2),(w3,g3))
    for base in (J(0),g2,g3,w2*g2+w3*g3,g3/2,g2/2):
        total=0
        for w,g in rows:
            g=g-base
            total += P0*w.dd.mag()+P1*(2*w.d*g.x+w.x*g.d).mag()
            total += max(Q(0),w.x.b)*sharp_cap()*g.x.mag()**2
        out.append(total)
    return min(out)


def moving(c,p):
    a,b,d,e=c
    x,y,z,w=[p[k] for k in corners(c)]
    lo=interval_lower(x,z,envelope((a,b,d,d),0),b-a)
    hi=interval_lower(y,w,envelope((a,b,e,e),0),b-a)
    vt=interval_lower(lo,hi,envelope(c,1),e-d)
    lo=interval_lower(x,y,envelope((a,a,d,e),1),e-d)
    hi=interval_lower(z,w,envelope((b,b,d,e),1),e-d)
    tv=interval_lower(lo,hi,envelope(c,0),b-a)
    return max(vt,tv)


if __name__=="__main__":
    from transfer_cells import price_points
    from hybrid import THRESHOLD
    constants()
    cells,prices=price_points()
    adjusted={k:v+l*(Q('.44860164')-THRESHOLD) for k,(v,l) in prices.items()}
    old=[interpolate(c, adjusted) for c in cells]
    new=[moving(c, adjusted) for c in cells]
    assert all(x>=y for x,y in zip(new,old))
    assert max(x-y for x,y in zip(new,old))>Q("4.6e-11")
    print(float(min(old)),float(min(new)),sum(x>y for x,y in zip(new,old)))
    print("max gain",float(max(x-y for x,y in zip(new,old))))
