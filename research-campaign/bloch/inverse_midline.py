"""OpenAI Codex. Interpolate from the previously verified v=.9 prices to v=.95."""
from inverse_moment_cap import Q,FILE,json,V,reprice,test,XS
from inverse_arc import interval_lower,envelope
from inverse_rim import R,point_lower52,records
from inverse_quarter import LEVEL

D=Q(9,10)


def check(target=LEVEL):
    assert __debug__ and target in (Q('.4497'),LEVEL) and R==Q('.59')
    assert test(2,target)>=target
    plain,_=records()
    old=sum((json.loads(FILE.with_name('inverse_'+name+'.json').read_text())
              for name in ('arc','subarc')),[])
    prices=reprice([r for r in old if Q(r[0][0]) in XS],target)
    for t in XS:
        r=plain[t,D]
        assert (Q(r['t']),Q(r['v']))==(t,D)
        prices[t,D]=point_lower52(r,R)
    for a,b in zip(XS,XS[1:]):
        lo,hi=[interval_lower(prices[a,v],prices[b,v],envelope((a,b,v,v),0),b-a)
               for v in (D,V)]
        middle=interval_lower(lo,hi,envelope((a,b,D,V),1),V-D)
        print(a,b,*map(float,(lo,hi,middle)),flush=True)
        assert middle>=target
    return (XS[0],XS[-1],D,Q(1))


if __name__=='__main__':
    for level in (Q('.4497'),LEVEL):
        print('covered',level,check(level),flush=True)
