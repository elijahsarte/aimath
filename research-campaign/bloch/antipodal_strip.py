"""Horizontal interpolation followed by one vertical step to the antipodal edge."""
from angle_cover import Q,R,RAISED,point_lower52,records,constants
from curvature import curvature,interval_lower,sharp_cap


def strips(d, *, threshold=RAISED):
    assert __debug__ and d<1 and 0 < threshold < R
    constants()
    sharp_cap()
    plain,_=records()
    xs=sorted(x for x,v in plain if v==d)
    assert (xs[0],xs[-1])==(Q(1,20),Q(2,5))
    row={x:point_lower52(plain[x,d],R) for x in xs}
    # Replace a weak row interval by a longer one from v=.95.
    alt=Q('.95')
    xs2=sorted(x for x,v in plain if v==alt)
    vals={}
    levels=[]
    for a,b in zip(xs,xs[1:]):
        edge=interval_lower(row[a],row[b],curvature((a,b,d,d),0),b-a)
        vertical=curvature((a,b,d,Q(1)),1)
        lower=interval_lower(edge,threshold,vertical,1-d)
        if lower<threshold:
            u=max(x for x in xs2 if x<=a)
            w=min(x for x in xs2 if x>=b)
            for key in (u,w):
                if key not in vals:
                    vals[key]=point_lower52(plain[key,alt],R)
            base=interval_lower(vals[u],vals[w],curvature((u,w,alt,alt),0),w-u)
            assert alt<d
            lower=max(lower,interval_lower(base,threshold,curvature((a,b,alt,Q(1)),1),1-alt))
        levels.append((lower,a,b))
    return sorted(levels)


if __name__=="__main__":
    levels=strips(Q('.974995'))
    assert len(levels)==73 and levels[0][0]>=RAISED
    print(len(levels),sum(x[0]>=RAISED for x in levels))
    print([(float(v),float(a),float(b)) for v,a,b in levels[:8]])
