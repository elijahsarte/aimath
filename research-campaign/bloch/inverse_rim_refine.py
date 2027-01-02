"""OpenAI Codex. Continue derivative separation from a horizontal exchange."""
from inverse_bisect import Q,FILE,json,V,reprice
from inverse_arc import improve,TemporaryDirectory,run,Path,UNIT,caps,covers,included
from inverse_quarter import LEVEL
XS=[Q(i,40) for i in range(14,18)]


def propose(rows,rounds=10):
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for key,dual,extra,lam in rows:
            t,v=map(Q,key)
            seed=dict(t=str(t),v=str(v),dual=[[i,str(Q(w,UNIT))] for i,w in dual],extra=extra,
                      **{'lambda':[str(Q(a,UNIT)) for a in lam]})
            yield improve((t,v),exe,seed,rounds,LEVEL)[1]


def generate():
    old=sum((json.loads(FILE.with_name('inverse_'+name+'.json').read_text())
              for name in ('arc','subarc')),[])
    rows=sorted([r for r in old if Q(r[0][0]) in XS],key=lambda r:-Q(r[0][0]))
    return list(propose(rows))


def verify(target=LEVEL):
    assert __debug__
    rows=json.loads(Path(__file__).with_suffix('.json').read_text())
    prices=reprice(rows,target)
    assert set(prices)=={(x,V) for x in XS}
    caps(prices)
    if target==LEVEL:
        rectangles=covers(prices,LEVEL)
        assert included((XS[0],XS[-2],V,Q(1)),rectangles)
        assert not included((XS[-2],XS[-1],V,Q(1)),rectangles)
    from inverse_moment_cap import cap,split,interval_lower,envelope
    for a,b in zip(XS,XS[1:]):
        floor=interval_lower(prices[a,V],prices[b,V],envelope((a,b,V,V),0),b-a)
        M=max(cap(x,y,d,e) for x,y in split(a,b,2) for d,e in split(V,Q(1),2))
        lower=floor-M*(1-V)**2/2
        print(a,b,float(lower),flush=True)
        assert lower>=target
    print('rim passed',target,flush=True)
    return prices


if __name__=='__main__':
    verify()
