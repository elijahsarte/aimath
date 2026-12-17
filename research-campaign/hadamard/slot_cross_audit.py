"""OpenAI Codex. Labeled permutation oracle for joint ordinary mask assignments."""
from itertools import permutations
from random import Random
from slot_cross import demands,assign

def run():
    assert __debug__
    rng=Random(118)
    yes=no=0
    for i in range(200):
        n=rng.randrange(1,5)
        lo,hi=[tuple((9**rng.randrange(4),rng.randrange(13)) for _ in range(size))
               for size in (n,6-n)]
        masks=tuple(rng.choice((3,6,10,12))for _ in lo)+tuple(rng.choice((7,11,19))for _ in hi)
        def totals(row):
            return tuple((sum(a for m,(a,h)in zip(row,lo+hi)if m>>j&1),
                          sum(h for m,(a,h)in zip(row,lo+hi)if m>>j&1))for j in range(5))
        expected={totals(x+y)for x in permutations(masks[:n])for y in permutations(masks[n:])}
        target=totals(masks)
        for b in (0,1):
            attempt=tuple((a,h+b*((j==0)-(j==1)))for j,(a,h)in enumerate(target))
            ok=assign(lo,hi,masks,attempt)
            assert ok==(attempt in expected)
            yes+=ok
            no+=not ok
        head=tuple(rng.randrange(17)for _ in range(5))
        exc,c=[tuple((rng.choice((-1,1)),2)for _ in head)for _ in range(2)]
        Z=tuple(tuple(rng.choice((-1,1))for _ in head)for _ in head)
        X=tuple(tuple(s*z for z in r)for (s,d),r in zip(exc,Z))
        W=tuple((0,0)+tuple(a//9**k%9 for k in range(4))for a,h in target)
        z=tuple(sum(r[j]*h for r,h in zip(Z,head))+
                sum(t*(1 if m>>j&1 else -1)*h for m,(a,h)in zip(masks,lo+hi))
                for j,(t,d) in enumerate(c))
        assert demands((head,60,lo,hi),X,exc,c,W,z)==target
    from slot_walk import allows
    extra=((16,16,14,14,0),60,((0,0),)*6,((0,0),)*12)
    exc=tuple((s,2)for s in (1,1,1,1,-1))
    c=((1,2),)*5
    X=tuple((s,)*5 for s,d in exc)
    for isolated in (None,0):
        signs=(0,)*5 if isolated is None else (1,)*5
        for b in (0,1):
            W=((6,12,b),)+((6,12,0),(0,12,0),(0,0,0),(0,0,0))
            context=(X,(3,)*6+(7,)*12,W)
            ok=allows((3,)*18,isolated,signs,(1,)*5,((0,),)*5,288,(frozenset([0]),)*5,
                      (144,(0,)*5,(extra,exc),(c,(0,)*10,(18288,)),context))
            assert ok==(b==0)
            for dx in (0,1):
                individual=((0,)*5,(0,)*5,((dx,)*5,)*5,None)
                ok=allows((3,)*18,isolated,signs,(1,)*5,((0,),)*5,288,(frozenset([0]),)*5,
                          (144,(0,)*5,(extra,exc),(c,(0,)*10,(18288,)),context,individual))
                assert ok==(b==dx==0)
    print('PASS',yes,no,200,4,8)

if __name__=='__main__':run()
