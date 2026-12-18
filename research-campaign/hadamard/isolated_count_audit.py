"""OpenAI Codex. Compare signed-partition graph counts with direct edge subsets."""
from isolated_count import across,internal,clean,Counter
from itertools import product,combinations

def dist(n,edges):
    out=Counter({(0,)*n:1})
    for i,j in edges:
        out.update({tuple(x+int(k==i or k==j)for k,x in enumerate(row)):v for row,v in out.items()})
    return out

def run():
    rows=dist(5,[(i,j) for i,j in combinations(range(5),2) if j>=2])
    assert sum(rows.values())==512
    cases=0
    for d in product(range(4),range(4),range(5),range(5),range(5)):
        assert internal(clean(d[:2]),clean(d[2:]))==rows[d]
        cases+=1
    rows=dist(8,[(i,j+4) for i,j in product(range(4),repeat=2)if max(i,j)>=2])
    assert sum(rows.values())==4096
    choices=list(product(range(3),range(3),range(5),range(5)))
    for x,y in product(choices,repeat=2):
        assert across(clean(x[:2]),clean(x[2:]),clean(y[:2]),clean(y[2:]))==rows[x+y]
        cases+=1
    print('PASS',cases)

if __name__=='__main__':run()
