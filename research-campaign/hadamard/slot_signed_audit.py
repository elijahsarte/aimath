"""OpenAI Codex. Signed residual projection against labeled full edge enumeration."""
from random import Random
from itertools import combinations,product
from slot_signed import projection
from slot_residual import residual,labels

def direct(cols,signs,r,mass,pos,target,req):
    n=len(cols)
    d=[2*m.bit_count()-3 for m in cols]
    a=[1+3*b for b in d]
    choices=[tuple(z for z in combinations(range(n),k)
                   if sum(a[i]for i in z)==m and sum(cols[i]&1 for i in z)==p)
             for k,m,p in zip(r,mass,pos)]
    for pick in product(*choices):
        y=[b+4*sum(t for t,z in zip(labels,pick)if i in z)for i,b in enumerate(a)]
        if sum(x*x for x in y)!=target:continue
        if any(sum(y[i]for i in z)not in allowed for z,allowed in zip(pick,req)):continue
        need=[[(b+s)//2-sum(i in z and val==s for val,z in zip(signs,pick))
               for s in (-1,1)]for i,b in enumerate(d)]
        if min(map(min,need))<0:continue
        for edges in combinations(tuple(combinations(range(n),2)),sum(map(sum,need))//2):
            actual=[[0,0]for i in range(n)]
            for i,j in edges:
                actual[i][cols[j]&1]+=1
                actual[j][cols[i]&1]+=1
            if actual==need:return True
    return False

def run():
    assert __debug__
    rng=Random(317)
    yes=no=strict=0
    for trial in range(400):
        n=rng.randrange(2,6)
        cols=tuple(sorted(rng.choices((3,6,7,14,15,30),k=n)))
        signs=tuple(rng.sample((-1,-1,1,1,1),5))
        d=tuple(2*m.bit_count()-3 for m in cols)
        slots=[[(b-1)//2,(b+1)//2]for b in d]
        edges=list(combinations(range(n),2))
        for i,j in rng.sample(edges,rng.randrange(len(edges)+1)):
            if slots[i][cols[j]&1] and slots[j][cols[i]&1]:
                slots[i][cols[j]&1]-=1
                slots[j][cols[i]&1]-=1
        adj=[sum((rng.sample([i for i,s in enumerate(signs)if (s>0)==k],x)
                  for k,x in enumerate(row)),[])for row in slots]
        def sums(v):return tuple(sum(x for x,z in zip(v,adj)if j in z)for j in range(5))
        r=sums([1]*n)
        a=[1+3*b for b in d]
        mass=sums(a)
        pos=sums([m&1 for m in cols])
        y=[x+4*sum(labels[j]for j in z)for x,z in zip(a,adj)]
        req=tuple(frozenset([x])for x in sums(y))
        energy=sum(x*x for x in y)
        if trial%2:signs=tuple(rng.sample(signs,5))
        args=cols,signs,r,mass,pos,energy,req
        result=projection(*args)
        assert result==direct(*args),args
        if trial%2==0:assert result
        assert residual(d,r,mass,req,energy)
        yes+=result
        no+=not result
        if not result:strict+=1
    assert strict>0
    print('PASS',yes,no)
if __name__=='__main__':run()
