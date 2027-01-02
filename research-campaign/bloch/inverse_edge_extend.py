"""OpenAI Codex. Extend the Hermite argument down to v=.95."""
from inverse_edge_slope import Q,R,T,FILE,UNIT,Path,json,evaluate,curvature
from inverse_edge_strip import V,cap,reprice,OUT,interval_lower
from inverse_slope_cover import P0,P1,bounds,bound,slope,THIRTEEN
from inverse_weighted_kernel import weighted
from moving import I
from functools import lru_cache

LEVEL=Q('.451503')


@lru_cache(None)
def vertical(a,b,d,e):
    t=I(a,b)
    x=t*t
    v=I(V,1)
    beta=I(min(d,e),max(d,e))
    u=I(1,1)
    w1=[I(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))]
    w2=[(1+x)*(1-v)/(4*(1-x*v))]
    w3=[u-w1[0]-w2[0]]
    for sign,row in ((1,w1),(-1,w2)):
        den=1+sign*x*v
        row.append(sign*(1-x*x)/(4*den*den))
        row.append(-2*sign*x*row[-1]/den)
        row.append(-3*sign*x*row[-1]/den)
    w3.extend(-p-q for p,q in zip(w1[1:],w2[1:],strict=True))
    den=1+x*v*v
    g=2*t/den
    h=-4*t*x*v/(den*den)
    j=-4*t*x*(1-3*x*v*v)/(den*den*den)
    P2,P3,_=weighted()
    total=Q(0)
    for (w,k,l,m),p,q,r in ((w1,-beta,I(0),I(0)),(w2,-beta,I(0),I(0)),(w3,g-beta,h,j)):
        total+=P0*m.mag()+P1*(3*l*p+3*k*q+w*r).mag()
        total+=P2*(3*k*p*p+3*w*p*q).mag()+P3*(w*p*p*p).mag()
    return total


def data(file=FILE):
    values={}
    for t,weights,extra,la,be in json.loads(file.read_text()):
        assert all(type(x)==int for x in [la,be]+[w for _,w in weights])
        t=Q(t)
        assert t not in values and Q('.2')<=Q(be,UNIT)<=Q('.55')
        dual=[(i,Q(w,UNIT)) for i,w in weights]
        l,r=Q(la,UNIT),Q(be,UNIT)
        values[t]=(evaluate(t,dual,l,r,extra)[0],l,r)
    assert all(0<=l<=2/(1-V) for x,l,r in values.values())
    assert sorted(values)==[Q(j,40) for j in range(15,18)]
    return values


def endpoints():
    rows=[r for r in json.loads(OUT.read_text()) if Q(r[0][1])==V and Q(r[0][0])*40 in (15,16,17)]
    values=reprice(rows,T)
    assert len(values)==len(rows)==3
    return {Q(k[0]):(values[Q(k[0]),V],Q(sum(lam),UNIT)) for k,_,_,lam in rows}


def gaps(values,prices,level):
    xs=sorted(values)
    for a,b in zip(xs,xs[1:]):
        def tangent(t):
            x,l,r=values[t]
            return x-l*(level-T)
        def price(t):
            x,l=prices[t]
            return x+l*(level-T)
        lower=interval_lower(tangent(a),tangent(b),curvature(a,b),b-a)
        M=vertical(a,b,values[a][2],values[b][2])
        mid=interval_lower(price(a),price(b),cap((a,b,V,V),0),b-a)
        yield lower,mid-level-M*(1-V)**3/6


def check():
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert R==Q('.59') and V==Q(19,20)
    values=data()
    prices=endpoints()
    assert set(values)==set(prices)
    old=list(gaps(values,prices,T))
    assert min(y for x,y in old)>Q('.000109')
    new=list(gaps(values,prices,LEVEL))
    assert len(new)==2 and min(x for x,y in new)>Q('.000003')
    assert min(y for x,y in new)>Q('.000108')
    assert min(x for x,y in gaps(values,prices,LEVEL+Q('.000001')))<0
    for a,b in new:
        print('extended',LEVEL,float(a),float(b),flush=True)


if __name__=='__main__':
    check()
