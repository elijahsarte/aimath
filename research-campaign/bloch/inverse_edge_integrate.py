"""OpenAI Codex. Integrate the local curvature bound arc by arc."""
from functools import cache
from itertools import combinations_with_replacement
from inverse_edge_cross import Q, GRID, FILE, json, evaluate
from inverse_edge_real import prepare, diagonal
from inverse_edge_pair import interval_passes


def test(p,l,T,offset):
    assert __debug__ and len(p)==len(l)==len(GRID)
    assert all(c>T and 0<w<1 for c,w,_ in l)
    weak=[i for i in range(len(p)) if not interval_passes(p,l,i,T,offset)]
    prices={(a,a):2*b for a,b in diagonal(T).items()}
    for pair,rec in json.loads(FILE.read_text()).items():
        j,k=[GRID.index(int(x)) for x in pair.split()]
        assert j<k and (j,k) not in prices
        prices[j,k]=evaluate(j,k,rec,T)[0]

    @cache
    def upper(i,a):
        chain=range(a,i+1) if a<=i else range(a-1,i-1,-1)
        dist=Q(0)
        bound=T-offset*l[a][2]
        for k in chain:
            cap,width,_=l[k]
            bound+=(cap-T)*width*(dist+width/2)
            dist+=width
        if dist<=1:
            return bound

    witness={}
    for i,j in combinations_with_replacement(weak,2):
        options=[(v-upper(i,a)-upper(j,b),a,b)
                 for (a,b),v in prices.items()
                 if upper(i,a) is not None and upper(j,b) is not None]
        witness[i,j]=max(options,default=(-1,0,0))
    margin=min(v[0] for v in witness.values())
    print(T,offset,len(weak),len(witness),float(margin),
          [GRID[i] for i in weak],flush=True)
    return margin

if __name__=='__main__':
    p,l=prepare()
    blocked={262,266,267,269,272,487,490,493,495,496}
    T=Q('.45233')
    for o in range(1747,1756):
        offset=Q(o,100000)
        while all(g in blocked or interval_passes(p,l,i,T+Q(1,1000000),offset)
                  for i,g in enumerate(GRID)):
            T+=Q(1,1000000)
            best=offset
    print(T,best,flush=True)
    assert test(p,l,T,best)>0
