"""Two-sided interpolation across weak angular nodes."""
from weighted_cover import Q,R,records,point_lower52
from moving import envelope
from bisect import bisect_left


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
                m=envelope((a[0],b[0],a[1],b[1]),axis)
                v=max(v,est-m*(h-x)*(y-h)/2)
    return v


def trial():
    assert __debug__
    a,_=records()
    k=Q(1,32),Q(17,20)
    nodes=[k,(Q(9,320),k[1]),(Q(3,80),k[1]),(k[0],Q(4,5)),(k[0],Q(9,10))]
    p={q:point_lower52(a[q],R) for q in nodes}
    x,y=bridge(k,p,0),bridge(k,p,1)
    print(float(p[k]),float(x),float(y))
    assert p[k]<Q('.448579') and x>Q('.4488683') and y>Q('.4488339')


if __name__=='__main__':
    trial()
