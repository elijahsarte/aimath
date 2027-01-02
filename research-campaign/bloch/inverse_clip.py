"""OpenAI Codex. Clip both ends of potential minimum arcs before joint comparison."""
from functools import cache
from itertools import combinations_with_replacement
from inverse_edge_cross import Q, GRID, FILE, json, evaluate
from inverse_edge_real import prepare, diagonal
from inverse_edge_pair import interval_passes,price
from math import isqrt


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
    def exclude(i,j):
        gap=price(p,j,T)+offset*l[j][2]-T
        if gap<=0:return Q(0)
        u=min(Q(2),2*gap/(l[i][0]-T))
        d=Q(isqrt((u*10**24).__floor__()),10**12)
        assert d*d<=u
        return d*(1+u/24+3*u*u/640)

    weak=[i for i in weak if exclude(i,i)+exclude(i,(i+1)%len(p))<=l[i][1]]

    @cache
    def upper(i,a):
        chain=range(a,i+1) if a<=i else range(a-1,i-1,-1)
        dist=Q(0)
        bound=T-offset*l[a][2]
        for k in chain:
            cap,width,_=l[k]
            if k==i:
                width-=exclude(i,(i+1)%len(p) if a<=i else i)
                assert width>=0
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
    assert len(weak)==10 and len(witness)==55
    return margin

if __name__=='__main__':
    assert __debug__
    p,l=prepare()
    assert test(p,l,Q('.45275'),Q('.0201'))>Q('.0013814')
