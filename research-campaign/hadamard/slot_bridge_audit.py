"""OpenAI Codex. Labeled tests of sign margins and their ordinary edge solver."""
from itertools import combinations
from random import Random
from slot_bridge import margins,solve
from corner_transfer import pairs

def run():
    assert __debug__
    rng=Random(617)
    sign=lambda:rng.choice((-1,1))
    yes=no=0
    for _ in range(500):
        n=rng.randrange(3,7)
        attrs=[tuple(rng.randrange(2)for j in range(3))for i in range(n)]
        h=[rng.randrange(1,12)for i in range(n)]
        edges=list(combinations(range(n),2))
        chosen=rng.sample(edges,rng.randrange(1,min(6,len(edges))+1))
        deg=[sum(i in e for e in chosen)for i in range(n)]
        def count(edges):
            return tuple(tuple(sum(attrs[u+v-i][j]for u,v in edges if i in (u,v))
                               for j in range(3))for i in range(n))
        def price(edges):return sum(h[i]*h[j]for i,j in edges)
        opts=[tuple(sorted({a,tuple(rng.randrange(d+1)for j in a)}))for d,a in zip(deg,count(chosen))]
        possible={price(z)for z in combinations(edges,len(chosen))
                  if all(sum(i in e for e in z)==deg[i]for i in range(n))
                  and all(a in choices for a,choices in zip(count(z),opts))}
        for target in (price(chosen),price(chosen)+1):
            result=solve(tuple(sorted(zip(deg,attrs,opts,h))),target)
            assert result==(target in possible)
            yes+=result
            no+=not result
    print('graph',yes,no)
    pos=neg=0
    for trial in range(500):
        c=tuple((sign(),2)for j in range(5))
        exc=tuple((sign(),2)for j in range(5))
        X=tuple(tuple(sign()for j in c)for i in exc)
        B=(0,)*10
        m=rng.choice((7,11,13,14,19))
        group=(rng.randrange(5),)
        head=[s if m>>j&1 else -s for j,(s,d)in enumerate(c)]
        tail=[sign()for i in range(10)]
        # Choose one signed row to meet all five adjacency identities.
        sets=[]
        for j,(t,b)in enumerate(c):
            v=exc[group[0]][0]*X[group[0]][j]-t
            choices=[z for z in combinations(range(len(tail)),2)
                     if abs(v-sum(tail[i]for i in z))<=2]
            if not choices:break
            sets.append(rng.choice(choices))
        if len(sets)<5:continue
        pins=tuple((0,2*rng.randrange(1,6),sum(1<<j for j,s in enumerate(sets)if i in s))
                   for i in range(len(tail)))
        h=rng.randrange(1,10)
        y=[rng.randrange(1,8)for j in range(4)]
        y.append(head[4]*(12+4*h-sum(v*a for (p,v,q),a in zip(pins,tail))-sum(a*b for a,b in zip(head,y))))
        if trial%2:y[-1]+=1
        options=[rng.randrange(1024)for i in range(10)]+[sum(1<<i for i,a in enumerate(tail)if a>0)]
        expected=set()
        for z in options:
            signs=[1 if z>>i&1 else -1 for i in range(10)]
            if sum(a*b for a,b in zip(head+signs,y+[r[1]for r in pins]))!=12+4*h:continue
            amounts=[]
            for j,(t,d)in enumerate(c):
                rhs=sum(signs[i]for i in sets[j])+t
                matches=[k for k in range(3)if exc[group[0]][0]*X[group[0]][j]+t*(2*k-2)==rhs]
                if not matches:break
                amounts.append(matches[0])
            if len(amounts)==5:expected.add(tuple(amounts))
        assert set(margins(exc,c,X,B,pins,y,m,group,h,options))==expected
        pos+=bool(expected)
        neg+=not expected
    assert pos and neg
    print('sign',pos,neg)
if __name__=='__main__':run()
