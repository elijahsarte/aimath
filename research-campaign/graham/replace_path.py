"""OpenAI Codex. Exhaust acyclic three-pair paths on up to five ordered sites."""
from itertools import combinations,product
from collections import Counter

def balance(n,moves):
    net=[0]*n
    for (i,j),v in moves.items():
        net[i]-=2*v
        net[j]+=v
    return net

def check():
    counts=Counter()
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        # Enumerate feasible move counts in topological order.
        def walk(i,stock,f):
            if i==n-1:
                if stock[-1]>=2 and any(f.values()):
                    yield f
                return
            for row in product(range(stock[i]//2+1),repeat=n-i-1):
                if 2*sum(row)>stock[i]:continue
                nxt=stock.copy()
                new=f.copy()
                for j,v in enumerate(row,i+1):
                    nxt[j]+=v
                    if v:new[i,j]=v
                yield from walk(i+1,nxt,new)
        for f in walk(0,[7]+[1]*(n-2)+[0],{}):
            before=balance(n,f)
            assert all(e in edges for e in f)
            for v in range(n-1):
                if v and not any(j==v for i,j in f):continue
                g=f.copy()
                site=v
                while site:
                    u=next(i for i,j in g if j==site and g[i,j])
                    g[u,site]-=1
                    site=u
                after=balance(n,g)
                if v:
                    assert all(after[i]+int(i==v)-2*int(i==0)>=before[i] for i in range(n))
                else:
                    assert 5+1+after[0]>=0
                counts[n]+=1
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
