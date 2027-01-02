"""OpenAI Codex. Single endpoint exclusion and two supplementary anchor pairs."""
from inverse_edge_cross import Q,GRID,Path,json,TemporaryDirectory,run,propose,evaluate,FILE
from inverse_edge_pair import prepare,interval_passes,price
from inverse_edge_real import diagonal
from functools import cache
from itertools import combinations_with_replacement

SPLIT=Q('.45275')
OFFSET=Q('.02')
ADD=Path(__file__).with_suffix('.json')

def generate():
    records={}
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i,j in [(266,272),(490,496)]:
            a,b=GRID.index(i),GRID.index(j)
            records[f'{i} {j}']=propose(a,b,exe,SPLIT,4)[1]
    return records


def cover(p,l,t,z,records):
    assert __debug__
    assert len(p)==len(l)==len(GRID) and all(c>t and 0<w<1 for c,w,_ in l)

    @cache
    def upper(i,a):
        segment=range(min(i,a),max(i+1,a))
        width=sum(l[k][1] for k in segment)
        if width>1:
            return None
        c=max(l[k][0] for k in segment)
        return t-z*l[a][2]+(c-t)*width**2/2

    weak=[]
    for i in range(len(p)):
        if interval_passes(p,l,i,t,z):
            continue
        if any(price(p,a,t)>=upper(i,a) for a in range(len(p)) if upper(i,a) is not None):
            continue
        weak.append(i)
    prices={(a,a):2*b for a,b in diagonal(t).items()}
    for pair,rec in records.items():
        j,k=[GRID.index(int(x)) for x in pair.split()]
        assert j<k and (j,k) not in prices
        prices[j,k]=evaluate(j,k,rec,t)[0]
    witness={}
    for i,j in combinations_with_replacement(weak,2):
        margin,a,b=max((v-upper(i,a)-upper(j,b),a,b)
                       for (a,b),v in prices.items()
                       if upper(i,a) is not None and upper(j,b) is not None)
        witness[GRID[i],GRID[j]]=(margin,GRID[a],GRID[b])
    return witness


def check():
    p,l=prepare()
    records=json.loads(FILE.read_text())|json.loads(ADD.read_text())
    assert len(records)==6
    witness=cover(p,l,SPLIT,OFFSET,records)
    print('count',len(witness),'margin',float(min(witness.values())[0]),flush=True)
    print([(k,float(v[0])) for k,v in witness.items() if v[0]<=0],flush=True)
    assert min(witness.values())[0]>0


if __name__=='__main__':
    check()
