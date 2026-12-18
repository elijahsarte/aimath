"""OpenAI Codex. A convex spline in distance on the two lower arcs."""
from inverse_edge_quadratic import (Q,HOT,KEYS,pack,CHAIN,json,original,price_grid,
    sharpen,refine,SPECIAL,interval_passes,params,gain,cost,THRESHOLD,jet)
from inverse_moment_cap import split


def spline(a,w,n=16):
    b=Q('.834126')
    assert 0<a<w<Q('.17')
    shape=jet(-w,Q(0),b)
    assert shape.d.a>0 and shape.dd.a>0
    def upper(t):
        y=-t+t**3/6
        v=jet(y,y,b).x
        assert v.a==v.b
        return v.a
    c=upper(Q(0))
    parts=[]
    for x,y in split(Q(0),a,n):
        u,v=c-upper(x),c-upper(y)
        assert 0<=u<v
        parts.append((x,y,u,(v-u)/(y-x)))
    return c,parts


def correction(parts,a,d,low):
    total=0
    for x,y,u,m in parts:
        if low:
            L,R=a-y,a-x
            A,B=u+m*(a-x),-m
        else:
            L,R=x,y
            A,B=u-m*x,m
        if L>=d:
            continue
        R=min(R,d)
        total+=A*((R**2-L**2)/2-(R**4-L**4)/24)
        total+=B*((R**3-L**3)/3-(R**5-L**5)/30)
    return total


def compare(spline,LEVEL,OFFSET,PAIRS):
    assert __debug__
    rows=json.loads(HOT.read_text())
    assert set(map(int,rows))==set(KEYS) and pack(rows,CHAIN)==rows
    p=price_grid(CHAIN,original()|rows)
    l=sharpen(refine(p))
    assert len(p)==len(l)==24 and all(c>LEVEL and 0<w<1 for c,w,_ in l)
    gaps=[]
    for i in range(24):
        if i not in SPECIAL:
            assert interval_passes(p,l,i,LEVEL,OFFSET)
            continue
        c,w,a,k,m,first_low=params(p,l,i)
        if k==1:
            cap,parts=spline(a,w)
            assert cap==c
            assert (c-LEVEL)*(1-w*w/6)>max(u+g*(y-x) for x,y,u,g in parts)
        else:
            m*=gain(i,l,c)
            assert (c-LEVEL)*(1-w*w/6)>m*w**k
        lo,hi=PAIRS[k]
        assert 0<min(lo,hi)<=max(lo,hi)<a and lo+hi>w
        for j,low in ((i,first_low),((i+1)%24,not first_low)):
            d=lo if low else hi
            endpoint=max(v-u*(LEVEL-THRESHOLD) for v,u in p[j][1])+OFFSET*l[j][2]
            if k==1:
                loss=(c-LEVEL)*(d*d/2-d**4/24+d**6/720)-correction(parts,a,d,low)
            else:
                loss=cost(d,c,w,a,k,m,low,LEVEL)
            assert endpoint>LEVEL+loss
            gaps.append(endpoint-LEVEL-loss)
    assert len(gaps)==8
    print('shifted spline',LEVEL,float(min(gaps)),flush=True)


def check():
    compare(spline,LEVEL,OFFSET,PAIRS)


LEVEL=Q('.4518085728')
OFFSET=Q('.0178289662764')
PAIRS={1:(Q('.0283782645'),Q('.1407092563')),
       2:(Q('.0402871498'),Q('.0409689266'))}


if __name__=='__main__':
    check()
