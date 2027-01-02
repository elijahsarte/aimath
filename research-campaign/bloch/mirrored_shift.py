"""OpenAI Codex. Interlace the shifted samples with their reflected certificates."""
from collections import defaultdict

from sample_center import samples, s, Q, THRESHOLD


def rows_from_reflection(values):
    nodes = defaultdict(list)
    for i, value in enumerate(values):
        q,k = divmod(i,s.GRID)
        t = Q(k,s.GRID)
        reflected = ((1-q)%4, (1-t)/(1+t)) if k else ((2-q)%4,Q(0))
        nodes[q,t].append(value)
        nodes[reflected].append(value)
    return sorted(nodes.items())


def geometry(q,t):
    u = s.j.mul([(1,0),(0,1),(-1,0),(0,-1)][q],s.j.unit(t))
    z = s.j.add(s.A0,s.j.scale(u,s.S))
    return u,z


def comparisons(rows):
    out = []
    for i, ((q,t), _) in enumerate(rows):
        (r,v), _ = rows[(i+1)%len(rows)]
        a,z = geometry(q,t)
        b,w = geometry(r,v)
        assert q==r or (r==(q+1)%4 and v==0)
        end = v if q==r else Q(1)
        x = (end-t)/(1+end*t)
        assert 0 < x < 1
        width = 2*(x-x**3/3+x**5/5)
        q2 = max(sum(x*x for x in z),sum(x*x for x in w))

        def cap(radius):
            assert q2 < radius**2 < 1
            k = radius/((1-radius*radius)*(radius*radius-q2))
            return s.S*s.S*k+1/(4*k*(1-radius*radius)**2)

        out.append((min(cap(Q(j,200)) for j in range(146,190)),width,a[1]))
    return out


def test(rows, bounds, target, threshold, offset):
    adjusted=[max(v-m*(threshold-THRESHOLD) for v,m in row)+offset*y
              for (_,row),(_,_,y) in zip(rows,bounds)]
    for i,(c,width,_) in enumerate(bounds):
        assert c > target and 0 < width < 1
        a,b=(2*(adjusted[j%len(rows)]-target)/(c-target) for j in (i,i+1))
        if min(a,b) < 0:
            return False
        if max(a,b) >= 2:
            continue
        a,b = (x*(1+x/24+3*x*x/640)**2 for x in (a,b))
        if max(0,width*width-a-b)**2 > 4*a*b:
            return False
    return True


def center(rows,bounds,target,threshold):
    low,high=Q(-1),Q(1)
    for i, ((_,row),(_,_,y)) in enumerate(zip(rows,bounds)):
        margin=max((c-target)*w*w/8 for c,w,_ in [bounds[i-1],bounds[i]])
        v=max(v-m*(threshold-THRESHOLD) for v,m in row)
        need=target+margin-v
        if y>0:
            low=max(low,need/y)
        elif y<0:
            high=min(high,need/y)
        elif need>0:
            return None
    if low<=high:
        return (low+high)/2


if __name__ == '__main__':
    assert __debug__
    assert s.A0[0] == s.C0[0] == 0
    rows=rows_from_reflection(samples())
    bounds=comparisons(rows)
    old=Q('.44860164')
    assert test(rows,bounds,old,old,Q('.0528665'))
    low,high=448601640,448700000
    while low+1<high:
        mid=(low+high)//2
        target=Q(mid,10**9)
        offset=center(rows,bounds,target,target)
        if offset is None:
            high=mid
        else:
            low=mid
    target=Q(low,10**9)
    offset=center(rows,bounds,target,target)
    assert offset is not None and test(rows,bounds,target,target,offset)
    print(len(rows),target,float(s.C0[1]-offset),flush=True)
