"""OpenAI Codex. Exhaustive controls for the two missing-edge degree tests."""
from isolated_corner import internal,across
from itertools import combinations,product

def sequences(n,edges):
    out={(0,)*n}
    for i,j in edges:
        out.update([tuple(x+int(k==i or k==j) for k,x in enumerate(r))for r in out])
    return out

def run():
    ni=na=0
    n=5
    E=[(i,j) for i,j in combinations(range(n),2) if j>=2]
    pool=sequences(n,E)
    for d in product(*(range(4 if i<2 else 5) for i in range(n))):
        assert internal(d[:2]+(0,)*3+d[2:])==(d in pool)
        ni+=1
    n=4
    E=[(i,j+n) for i in range(n)for j in range(n) if max(i,j)>=2]
    pool=sequences(2*n,E)
    types=list(product(range(3),range(3),range(5),range(5)))
    for x,y in product(types,repeat=2):
        assert across(x[:2]+(0,)*3+x[2:],y[:2]+(0,)*3+y[2:])==((x+y)in pool)
        na+=1
    print('PASS',ni,na)

if __name__=='__main__':run()
