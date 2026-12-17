"""OpenAI Codex. Labeled residual graphs and direct sign-vector checks."""
from random import Random
from itertools import combinations,product
from slot_local import hit,ordinary

def run():
    assert __debug__
    rng=Random(531)
    yes=no=0
    for trial in range(300):
        n=5
        signs=tuple(rng.randrange(2) for _ in range(n))
        vals=tuple(rng.choice((-2,0,3)) for _ in range(n))
        edges=list(combinations(range(n),2))
        def calc(mask):
            deg=[[0,0] for _ in vals]
            walks=[0]*n
            cost=0
            for k,(i,j) in enumerate(edges):
                if mask>>k&1:
                    deg[i][signs[j]]+=1
                    deg[j][signs[i]]+=1
                    walks[i]+=vals[j]
                    walks[j]+=vals[i]
                    cost+=vals[i]*vals[j]
            return deg,walks,cost
        d,w,h=calc(rng.randrange(1024))
        goals=tuple(tuple(sorted({a,rng.randrange(-4,6)}))for a in w)
        if trial%3==0:goals=((42,),)+goals[1:]
        rows=tuple((s,v,a,b,g)for s,v,(a,b),g in zip(signs,vals,d,goals))
        expected={z for m in range(1024)for e,l,z in [calc(m)]
                  if e==d and all(a in g for a,g in zip(l,goals))}
        for cost in expected|{h,h+1}:
            ok=hit(rows,cost)
            assert ok==(cost in expected)
            yes+=ok
            no+=not ok
    for _ in range(100):
        exc=tuple((rng.choice((-1,1)),rng.randrange(5))for _ in range(5))
        head=tuple(rng.randrange(16)for _ in range(5))
        lo,hi=[tuple((0,rng.randrange(10))for _ in range(n))for n in (5,6)]
        extra=head,45,lo,hi
        y=tuple(rng.randrange(-5,21) for _ in range(5))
        m=rng.randrange(32)
        q=rng.randrange(32)
        top=tuple(s if m>>i&1 else -s for i,(s,d)in enumerate(exc))
        cases={}
        for bot in product((-1,1),repeat=11):
            if (top+bot).count(1)!=13:continue
            v=sum(a*d for a,(_,d)in zip(top,exc))+sum(bot[:5])+3*sum(bot[5:])
            z=sum(a*h for a,h in zip(top,head))+sum(a*h for a,(_,h)in zip(bot,lo+hi))
            cases.setdefault(v,set()).add(z+45-60-sum(a for i,a in enumerate(y)if q>>i&1))
        for v in set(cases)|{1,3,12}:
            assert set(ordinary(extra,exc,y,m,q,v))==cases.get(v,set())
    # Synthetic common state: eighteen degree-one vertices of weight four.
    from slot_walk import allows
    cols=(3,)*18
    exc=tuple((s,2)for s in (1,1,-1,-1,-1))
    for isolated in (None,0):
        signs=((1,)*5 if isolated==0 else (0,)*5)
        for dot in (63,64):
            extra=((0,)*5,dot,((0,0),)*2,((0,0),)*16)
            for cost in (144,145):
                ok=allows(cols,isolated,signs,(1,)*5,((0,),)*5,288,
                          (frozenset([0]),)*5,(cost,(0,)*5,(extra,exc)))
                assert ok==(cost==144 and dot==64)
    print('PASS',yes,no,100,8)

if __name__=='__main__':run()
