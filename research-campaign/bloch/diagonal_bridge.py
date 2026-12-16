"""OpenAI Codex. Directional curvature for two-sided angular interpolation."""
from collections import defaultdict
from functools import lru_cache

from moving import J, I, Q, P0, P1, sharp_cap


@lru_cache(maxsize=12000)
def directional(a, b):
    dt, dv = (y-x for x,y in zip(a,b))
    t = J(I(min(a[0],b[0]),max(a[0],b[0])),dt)
    v = J(I(min(a[1],b[1]),max(a[1],b[1])),dv)
    tt = t*t
    w1 = J(Q(1,2))-(1-v)*(1-tt)/(4*(1+tt*v))
    w2 = (1+tt)*(1-v)/(4*(1-tt*v))
    w3 = J(Q(1,2))-tt*(1-v*v)/(2*(1-tt*tt*v*v))
    g2 = -4*dt/(1+tt)
    g3 = (2*dt*(v-1)*(1-tt*v)/((1+tt*v*v)*(1+tt))
          +2*dv*t/(1+tt*v*v))
    rows = list(zip((w1,w2,w3),(J(0),g2,g3)))
    bounds = []
    for base in (J(0),g2,g3,w2*g2+w3*g3,g3/2,g2/2):
        total = 0
        for w, speed in rows:
            g = speed-base
            total += P0*w.dd.mag()+P1*(2*w.d*g.x+w.x*g.d).mag()
            total += max(Q(0),w.x.b)*sharp_cap()*g.x.mag()**2
        bounds.append(total)
    return min(bounds)


def diagonal_bridge(point, prices, distance=Q(1,8)):
    rays = defaultdict(lambda:[[],[]])
    x,y = point
    for a,b in prices:
        t,v = a-x,b-y
        if t and v and max(abs(t),abs(v)) <= distance:
            rays[v/t][int(t>0)].append((abs(t),a,b))
    best = prices[point]
    for left,right in rays.values():
        for u,a,b in sorted(left)[:2]:
            for v,c,d in sorted(right)[:2]:
                s = u/(u+v)
                linear = (1-s)*prices[a,b]+s*prices[c,d]
                if linear > best:
                    best = max(best,linear-directional((a,b),(c,d))*s*(1-s)/2)
    return best


if __name__ == '__main__':
    assert __debug__
    from angle_cover import R,records,point_lower52
    k=Q(1,32),Q(17,20)
    a,_=records()
    nearby={p: point_lower52(rec,R) for p,rec in a.items()
            if max(abs(x-y) for x,y in zip(p,k))<=Q(1,8)}
    value=diagonal_bridge(k,nearby)
    assert value>=nearby[k]
    print(float(nearby[k]),float(value),flush=True)
