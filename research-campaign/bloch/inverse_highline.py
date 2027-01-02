"""OpenAI Codex. Two horizontal exchanges and vertical interpolation in two steps."""
from inverse_bisect import Q,FILE,json,V,reprice
from inverse_arc import interval_lower,envelope,generate
from inverse_quarter import LEVEL
W=Q(39,40)
XS=[Q(i,40) for i in range(14,18)]


def propose():
    return generate([(t,W) for t in XS],rounds=3,target=LEVEL)


def floors(rows,target):
    prices=reprice(rows,target)
    assert set(prices)=={(x,v) for x in XS for v in (V,W)}
    for a,b in zip(XS,XS[1:]):
        lo,hi=[interval_lower(prices[a,v],prices[b,v],envelope((a,b,v,v),0),b-a)
               for v in (V,W)]
        middle=interval_lower(lo,hi,envelope((a,b,V,W),1),W-V)
        top=interval_lower(hi,target,envelope((a,b,W,Q(1)),1),1-W)
        print(a,b,*map(float,(lo,hi,middle,top)),flush=True)
        yield min(middle,top)


def verify(target=LEVEL):
    assert __debug__
    rows=sum((json.loads(FILE.with_name('inverse_'+name+'.json').read_text())
              for name in ('arc','subarc','highline')),[])
    assert min(floors([r for r in rows if Q(r[0][0]) in XS],target))>=target
    print('highline',target,flush=True)


if __name__=='__main__':
    verify()
