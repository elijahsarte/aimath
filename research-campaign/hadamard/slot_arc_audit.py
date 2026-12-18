"""OpenAI Codex. Two-sided consistency checked on all admissible bit matrices."""
from slot_arc import propagate
from random import Random
from itertools import product

def run():
    assert __debug__
    rng=Random(187)
    yes=no=cut=0
    for _ in range(1000):
        n,m=rng.randrange(1,6),rng.randrange(1,6)
        def subsets(k):return tuple(sorted(set(rng.choices(range(1<<k),k=rng.randrange(1,5)))))
        L=tuple(subsets(m)for i in range(n))
        R=tuple(subsets(n)for j in range(m))
        result=propagate(L,R)
        feasible=False
        for rows in product(*L):
            cols=tuple(sum((v>>j&1)<<i for i,v in enumerate(rows))for j in range(m))
            if all(x in C for x,C in zip(cols,R)):
                feasible=True
                assert result and all(x in D for x,D in zip(rows+cols,result[0]+result[1]))
        if result:
            left,right=result
            for i,j in product(range(n),range(m)):
                assert {x>>j&1 for x in left[i]}=={y>>i&1 for y in right[j]}
            assert propagate(*result)==result
        yes+=feasible
        no+=not feasible
        cut+=result is None
    # A four-cycle with one disagreement passes every bit test.
    assert propagate(((0,3),(0,3)),((0,3),(1,2)))
    assert not any((a&1)==(b&1)and (a>>1)!=(b>>1)for a,b in product((0,3),repeat=2))
    print('PASS',yes,no,cut)
    from slot_arc import domain
    from paired_corner import both,transpose
    from stub_joint import records
    from itertools import combinations
    for i,exc,o,dual,graphs,*rest in records():
        if i!=14 or not dual:continue
        data=both(exc,o,dual[0],graphs[0])
        if data:break
    c=dual[0][0]
    X,cols,B,masks=data[0]
    Y=transpose(exc,c,X)
    signs=tuple(sum(1<<k for k,z in enumerate(masks)if z>>j&1)for j in range(5))
    trials=hits=0
    for m in sorted(set(cols))[:3]:
        head=tuple(s*(2*(m>>j&1)-1)for j,(s,d)in enumerate(exc))
        n=13-head.count(1)
        expected={}
        for pick in combinations(range(18),n):
            z=sum(1<<k for k in pick)
            q=0
            for j,(t,d)in enumerate(c):
                dot=t*(sum(x*y for x,y in zip(head,Y[j]))+18-2*(z^signs[j]).bit_count())
                if dot not in (-1,3):break
                if dot==3:q|=1<<j
            else:
                v=sum(x*d for x,(_,d)in zip(head,exc))
                v+=sum((1 if z>>k&1 else -1)*(2*u.bit_count()-3)for k,u in enumerate(masks))
                expected.setdefault((q,v),set()).add(z)
        for q,v in set(expected)|{(0,0),(31,4)}:
            assert set(domain(c,exc,Y,masks,m,q,v))==expected.get((q,v),set())
            trials+=1
            hits+=len(expected.get((q,v),set()))
    assert hits>0
    print('columns',trials,hits)
if __name__=='__main__':run()
