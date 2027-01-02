"""OpenAI Codex. Independent choices of labeled ordinary neighbors and residual edges."""
from itertools import combinations,product
from random import Random
from slot_residual import residual,labels
from slot_overlap import overlap
from slot_balance import feasible

def exact(o,r,mass,req,energy):
    n=len(o)
    a=tuple(1+3*d for d in o)
    choices=[tuple(c for c in combinations(range(n),k)if sum(a[i]for i in c)==m)
             for k,m in zip(r,mass)]
    for z in product(*choices):
        d=tuple(x-sum(i in c for c in z)for i,x in enumerate(o))
        if min(d)<0 or max(d)>=n or sum(d)%2:continue
        y=tuple(x+4*sum(s for s,c in zip(labels,z)if i in c)for i,x in enumerate(a))
        if sum(t*t for t in y)!=energy:continue
        if any(sum(y[i]for i in c)not in allowed for c,allowed in zip(z,req)):continue
        for edges in combinations(tuple(combinations(range(n),2)),sum(d)//2):
            if d==tuple(sum(i in e for e in edges)for i in range(n)):return True
    return False

def run():
    assert __debug__
    rng=Random(9182)
    yes=no=0
    for trial in range(600):
        n=rng.choice((3,4,5))
        o=tuple(sorted(rng.choices((1,3,5),weights=(3,5,1),k=n)))
        adj=[set()for i in o]
        edges=tuple(combinations(range(n),2))
        for i,j in rng.sample(edges,rng.randrange(len(edges)+1)):
            if len(adj[i])<o[i] and len(adj[j])<o[j]:
                adj[i].add(j)
                adj[j].add(i)
        masks=[rng.sample(range(5),d-len(c))for d,c in zip(o,adj)]
        def sums(values):return tuple(sum(v for v,c in zip(values,masks)if j in c)for j in range(5))
        r=sums([1]*n)
        a=tuple(1+3*d for d in o)
        y=tuple(x+4*sum(labels[j]for j in c)for x,c in zip(a,masks))
        m=sums(a)
        v=sums(y)
        e=sum(x*x for x in y)
        if trial%2:
            i,j=rng.sample(range(5),2)
            v=tuple(x+4*labels[k]*int(k in (i,j))for k,x in enumerate(v))
            e+=32
        req=tuple(frozenset((x,x+4*rng.randrange(-2,3)))for x in v)
        args=o,r,m,req,e
        test=residual(*args)
        assert test==exact(*args),args
        if trial%2==0:assert test
        if test:assert overlap(labels,r,sum(x*x for x in a),m,req,e)
        yes+=test
        no+=not test
    r=(1,1,1,0,0)
    m=(10,10,10,0,0)
    v=tuple(frozenset([x])for x in (2,-2,2,0,0))
    args=labels,r,700,m,v,572
    assert feasible(*args) and overlap(*args)
    assert not residual((3,)*7,r,m,v,572)
    print('PASS',yes,no,1)
if __name__=='__main__':run()
