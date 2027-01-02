"""OpenAI Codex. Refine the last three vertical continuations using v=39/40."""
from inverse_strip_refine import Q,Path,json,refine,V,OUT,trial,DATA
from inverse_angular_run import cap,split,coherent,interval_lower
from inverse_bisect import reprice
HERE=Path(__file__).with_suffix('.json')
W=Q(39,40)
XS=[Q(i,40) for i in range(14,18)]


def initial():
    from inverse_arc import generate
    rows=generate([(x,W) for x in XS],rounds=3,target=Q('.45'))
    return list(refine(rows,14))


def test(target):
    raw=json.loads(HERE.read_text())+[r for r in json.loads(OUT.read_text()) if Q(r[0][1])==V and Q(r[0][0]) in XS]
    p=reprice(raw,target)
    assert set(p)=={(x,y) for x in XS for y in (V,W)}
    for a,b in zip(XS,XS[1:]):
        lo,hi=(interval_lower(p[a,y],p[b,y],cap((a,b,y,y),0),b-a) for y in (V,W))
        middle=interval_lower(lo,hi,cap((a,b,V,W),1),W-V)
        c=min(cap((a,b,W,Q(1)),1),max(coherent(i,j,k,l) for i,j in split(a,b,2) for k,l in split(W,Q(1),2)))
        top=hi-c*(1-W)**2/2
        print(a,b,*map(float,(lo,hi,middle,top)),flush=True)
        yield middle,top
