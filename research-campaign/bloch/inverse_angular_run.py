"""OpenAI Codex. Recentered and coherent bounds for adjacent angular strips."""
from inverse_slope_finish import Q,cap,interval_lower,levels,corners
from inverse_moment_cap import cap as coherent,split
from inverse_arc import reprice,generate,Path,json
from inverse_bisect import V
from inverse_slope_cover import slope,THIRTEEN,bounds,bound,band

L=Q('.4505')
DATA=Path(__file__).with_suffix('.json')


def initial():
    return generate([(Q(2,5),Q('.9'))],rounds=4,target=Q('.4515'))


def trial(target,extra=None):
    assert __debug__ and slope(THIRTEEN)<Q('.40819') and bounds() and bound()<Q('1.769')
    cells,p=levels(target)
    t=[Q(j,40) for j in range(3,18) if j!=9]
    assert cells==[(a,b,Q(".9"),V) for a,b in zip(t,t[1:])]+[(Q(".075"),Q(".1"),Q(".8"),Q(".9"))]
    if extra:
        p.update(reprice(extra,target))
    for c in cells:
        a,b,d,e=c
        x,y,z,w=[p[k] for k in corners(c)]
        lo=interval_lower(x,z,cap((a,b,d,d),0),b-a)
        hi=interval_lower(y,w,cap((a,b,e,e),0),b-a)
        lower=interval_lower(lo,hi,cap(c,1),e-d)
        upper=1
        if e==V:
            C=cap((a,b,e,Q(1)),1)
            if hi-C*(1-V)**2/2<target:
                C=min(C,max(coherent(i,j,k,l) for i,j in split(a,b,2) for k,l in split(V,Q(1),2)))
            upper=hi-C*(1-V)**2/2
        print(a,b,d,*map(float,(lo,hi,lower,upper)),flush=True)
        yield min(lower,upper)


def renew():
    from inverse_rim_refine import propose
    rows=json.loads(DATA.with_name('inverse_subarc.json').read_text())
    return list(propose([r for r in rows if Q(r[0][0])==Q(13,40)],rounds=8))


def check(target=L):
    assert target<=band()
    rows=json.loads(DATA.read_text())
    assert {tuple(map(Q,row[0])) for row in rows}=={(Q(2,5),Q('.9')),(Q(13,40),V)}
    result=list(trial(target,rows))
    assert len(result)==14 and min(result)>=target
    print('upper angular strips',target,flush=True)


if __name__=='__main__':
    check()
