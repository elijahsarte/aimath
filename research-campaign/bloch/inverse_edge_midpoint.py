"""OpenAI Codex. Exchange tangent certificates between consecutive witnesses."""
from inverse_edge_extend import (Q,T,V,FILE,UNIT,Path,json,evaluate,curvature,vertical,
                                 endpoints,cap,interval_lower,slope,THIRTEEN,P1,bounds,bound,data)
from collections import Counter

NEW=Path(__file__).with_suffix('.json')


def combine(a,b):
    weights=Counter()
    mid=(Q(a[0])+Q(b[0]))/2
    cuts=[]
    keys={}
    for row in (a,b):
        for i,w in row[1]:
            if i>=426:
                u=tuple(row[2][i-426])
                if u not in keys:
                    keys[u]=len(cuts)+426
                    cuts.append(list(u))
                i=keys[u]
            weights[i]+=w
    return [str(mid),[[i,w//2] for i,w in sorted(weights.items())],cuts,(a[3]+b[3])//2,(a[4]+b[4])//2]


def generate():
    from inverse_edge_slope import generate as refine
    old=sorted(json.loads(FILE.read_text()),key=lambda row:Q(row[0]))
    seed=[combine(a,b) for a,b in zip(old,old[1:])]
    return refine([Q(33,80),Q(31,80)],6,seed)


def enlarged():
    values=data()
    for t,weights,extra,la,be in json.loads(NEW.read_text()):
        t=Q(t)
        assert t not in values and all(type(x)==int for x in [la,be]+[w for _,w in weights])
        l,r=Q(la,UNIT),Q(be,UNIT)
        assert 0<=l<=2/(1-V) and Q('.2')<=r<=Q('.55')
        dual=[(i,Q(w,UNIT)) for i,w in weights]
        values[t]=(evaluate(t,dual,l,r,extra)[0],l,r)
    assert sorted(values)==[Q(j,80) for j in range(30,35)]
    return values


def margins(values,prices,level):
    def tangent(t):
        x,l,_=values[t]
        return x-l*(level-T)
    def price(t):
        x,l=prices[t]
        return x+l*(level-T)
    ts=sorted(prices)
    for a,b in zip(ts,ts[1:]):
        lower=interval_lower(price(a),price(b),cap((a,b,V,V),0),b-a)
        m=(a+b)/2
        for l,r in ((a,m),(m,b)):
            v=interval_lower(tangent(l),tangent(r),curvature(l,r),r-l)
            M=vertical(l,r,values[l][2],values[r][2])
            yield v,lower-level-M*(1-V)**3/6


def check():
    assert __debug__ and slope(THIRTEEN)<P1 and bounds() and bound()<Q('1.769')
    assert V==Q(19,20) and T==Q('.4515')
    values=enlarged()
    prices=endpoints()
    assert sorted(prices)==[Q(j,40) for j in range(15,18)]
    level=Q('.451577')
    gaps=list(margins(values,prices,level))
    assert len(gaps)==4 and min(x for x,y in gaps)>Q('.000001')
    assert min(y for x,y in gaps)>Q('.000086')
    assert min(x for x,y in margins(values,prices,level+Q('.000001')))<0
    print('midpoint',level,[(float(x),float(y)) for x,y in gaps])


if __name__=='__main__':
    check()
