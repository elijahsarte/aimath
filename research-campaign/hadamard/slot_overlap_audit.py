"""OpenAI Codex. Exhaust all ten pair choices with labeled controls."""
from itertools import combinations,product
from random import Random
from slot_overlap import possible,overlap

def run():
    assert __debug__
    rng=Random(1941)
    edges=tuple(combinations(range(5),2))
    t=(-1,-1,-1,1,1)
    yes=no=0
    for trial in range(100):
        r=tuple(rng.randrange(3)for _ in t)
        cap=tuple(rng.randrange(2*u+1)for u in r)
        cases=set()
        for pick in product(*(range(1+min(r[i],r[j]))for i,j in edges)):
            spoke=[0]*5
            vals=[0]*5
            for (i,j),k in zip(edges,pick):
                spoke[i]+=k
                spoke[j]+=k
                vals[i]+=k*t[i]*t[j]
                vals[j]+=k*t[i]*t[j]
            if all(a<=b for a,b in zip(spoke,cap)):cases.add(tuple(vals))
        pivot=rng.choice(sorted(cases))
        domains=tuple((a,rng.randrange(-3,4))for a in pivot)
        totals={sum(v)//2 for v in cases if all(a in opt for a,opt in zip(v,domains))}
        for k in range(-4,5):
            ok=possible(r,cap,domains,k)
            assert ok==(k in totals)
            yes+=ok
            no+=not ok
    for trial in range(100):
        d=tuple(rng.choice((1,3,5))for _ in range(8))
        adj=[set()for k in d]
        for j in range(5):
            for i in rng.sample(range(8),rng.randrange(4)):
                if len(adj[i])<d[i]:adj[i].add(j)
        def sums(v):return tuple(sum(a for a,z in zip(v,adj)if j in z)for j in range(5))
        r=sums([1]*8)
        a=tuple(1+3*k for k in d)
        y=tuple(u+4*sum(t[j]for j in z)for u,z in zip(a,adj))
        req=tuple(frozenset([v])for v in sums(y))
        assert overlap(t,r,sum(u*u for u in a),sums(a),req,sum(u*u for u in y))
    from slot_balance import feasible
    args=t,(1,1,1,0,0),300,(10,10,10,0,0),tuple(frozenset([v])for v in (-2,6,6,0,0)),140
    assert feasible(*args) and not overlap(*args)
    print('PASS',yes,no,100,1)
if __name__=='__main__':run()
