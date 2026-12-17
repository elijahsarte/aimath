"""OpenAI Codex. Cover the four angular residuals near the narrow band."""
from inverse_bisect import Q,FILE,json,V,reprice
from inverse_arc import interval_lower,envelope,generate
from inverse_quarter import LEVEL
from inverse_rim import R,point_lower52,records

XS=[Q(j,40) for j in range(3,7)]
D=Q('.9')


def propose():
    return generate([(x,D) for x in XS],rounds=4,target=Q('.45025'))


def floor(target,old=False):
    assert __debug__ and R==Q('.59')
    upper=json.loads(FILE.with_name('inverse_subarc.json').read_text())
    prices=reprice([r for r in upper if Q(r[0][0]) in XS],target)
    if old:
        plain,_=records()
        for x in XS:
            r=plain[x,D]
            assert (Q(r['t']),Q(r['v']))==(x,D)
            prices[x,D]=point_lower52(r,R)
    else:
        lower=json.loads(FILE.with_name('inverse_lowline.json').read_text())
        prices.update(reprice(lower,target))
    assert set(prices)=={(x,y) for x in XS for y in (D,V)}
    floors=[]
    for a,b in zip(XS,XS[1:]):
        lo,hi=[interval_lower(prices[a,v],prices[b,v],envelope((a,b,v,v),0),b-a)
               for v in (D,V)]
        middle=interval_lower(lo,hi,envelope((a,b,D,V),1),V-D)
        print(a,b,*map(float,(lo,hi,middle)),flush=True)
        floors.append(middle)
    return min(floors)


def check(target=LEVEL):
    assert floor(target)>=target
    return (XS[0],XS[-1],D,V)


if __name__=='__main__':
    print('covered',LEVEL,check(),flush=True)
