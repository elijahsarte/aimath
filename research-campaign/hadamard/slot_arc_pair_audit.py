"""OpenAI Codex. Direct product oracle with common signs and pair counts."""
from random import Random
from itertools import product
from slot_arc_pair import close,propagate

def degrees(heads,bits,bound):
    deg=[0]*len(bits)
    for i,x in enumerate(bits):
        for j,y in enumerate(bits[:i]):
            v=(heads[i]&heads[j]).bit_count()+(x&y).bit_count()-bound
            if v not in (0,1):return None
            deg[i]+=v
            deg[j]+=v
    return tuple(deg)

def run():
    assert __debug__
    rng=Random(407)
    yes=no=cut=0
    for i in range(500):
        n,m=rng.randrange(2,5),rng.randrange(2,5)
        def transpose(rows):return tuple(sum((x>>j&1)<<k for k,x in enumerate(rows))for j in range(m))
        def heads(size):return tuple(rng.randrange(4)for _ in range(size))
        while True:
            x=tuple(rng.randrange(1<<m)for j in range(n))
            y=transpose(x)
            a,b=heads(n),heads(m)
            t=rng.randrange(2)
            u,v=degrees(a,x,t),degrees(b,y,t)
            if u is not None and v is not None:break
        L=tuple(tuple(sorted({p,rng.randrange(1<<m),rng.randrange(1<<m)}))for p in x)
        R=tuple(tuple(sorted({p,rng.randrange(1<<n),rng.randrange(1<<n)}))for p in y)
        if i%2:u=tuple(rng.randrange(n)for p in u)
        r=close(L,R,a,b,u,v,t)
        assert propagate(L,R)
        feasible=False
        for rows in product(*L):
            cols=transpose(rows)
            if any(z not in C for z,C in zip(cols,R)):continue
            if degrees(a,rows,t)!=u or degrees(b,cols,t)!=v:continue
            feasible=True
            assert r and all(p in C for p,C in zip(rows+cols,r[0]+r[1]))
        if not i%2:assert feasible
        if r:assert r==close(*r,a,b,u,v,t)
        yes+=feasible
        no+=not feasible
        cut+=r is None
    L,R=((0,3),(0,3)),((0,3),(1,2))
    zeros=(0,0)
    assert propagate(L,R)==(L,R)
    assert degrees(zeros,(0,3),0)==degrees(zeros,(0,1),0)==zeros
    assert close(L,R,zeros,zeros,zeros,zeros,0) is None
    print('PASS',yes,no,cut)
if __name__=='__main__':run()
