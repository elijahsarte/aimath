"""OpenAI Codex. Exhaustive tiny sign assignments for edge implication closure."""
from itertools import product
from random import Random
from slot_arc_pair import close
from slot_arc_pair_audit import degrees
from slot_reciprocal import consensus

def run():
    assert __debug__
    rng=Random(965)
    for _ in range(500):
        n=rng.randrange(1,10)
        attrs=tuple((rng.randrange(3),rng.randrange(2))for i in range(n))
        hi=rng.randrange(1<<n)
        lo=hi&rng.randrange(1<<n)
        test=lo|hi&rng.randrange(1<<n)
        def total(x):return tuple(sum(a[j]for i,a in enumerate(attrs)if x>>i&1)for j in range(2))
        q=total(test) if rng.randrange(2) else (0,1)
        d=test.bit_count()
        l,h=hi,lo
        ok=False
        for x in range(1<<n):
            if x&lo==lo and x&hi==x and x.bit_count()==d and total(x)==q:
                ok=True
                l&=x
                h|=x
        assert consensus(attrs,d,lo,hi,q)==((l,h)if ok else None)
    yes=no=cut=strict=0
    for i in range(600):
        n,m=rng.randrange(2,5),rng.randrange(2,5)
        def trans(rows):return tuple(sum((x>>j&1)<<k for k,x in enumerate(rows))for j in range(m))
        a,b=(0,)*n,(0,)*m
        while True:
            x=tuple(rng.randrange(1<<m)for j in range(n))
            y=trans(x)
            u,v=degrees(a,x,0),degrees(b,y,0)
            if u is not None and v is not None:break
        def families(vals,k):
            return tuple(tuple(sorted({p,*rng.sample(range(1<<k),min(5,1<<k))}))for p in vals)
        def val(z,i,attrs):
            return (sum(attrs[j][0]for j,q in enumerate(z)if j!=i and z[i]&q),)
        def walks(vals,F):
            attrs=tuple((j,)for j in range(len(vals)))
            return attrs,tuple({z:val(vals,j,attrs)for z in family}for j,family in enumerate(F))
        L,R=families(x,m),families(y,n)
        w,t=walks(x,L),walks(y,R)
        if i%2:
            k=rng.randrange(n)
            w[1][k].update(dict.fromkeys(L[k],(rng.randrange(n),)))
        args=L,R,a,b,u,v,0,w,t
        old=close(*args)
        new=close(*args,True)
        feasible=False
        for rows in product(*L):
            cols=trans(rows)
            if any(z not in C for z,C in zip(cols,R)):continue
            if degrees(a,rows,0)!=u or degrees(b,cols,0)!=v:continue
            if any(val(seq,k,T[0])!=T[1][k][z] for seq,T in ((rows,w),(cols,t))
                   for k,z in enumerate(seq)):continue
            feasible=True
            assert new and all(p in C for p,C in zip(rows+cols,new[0]+new[1]))
        if not i%2:assert feasible
        yes+=feasible
        no+=not feasible
        cut+=new is None
        strict+=old is not None and new is None
    L=((1,2,4,8),)*4
    R=(tuple(range(16)),)*4
    a=(0,)*4
    u=(1,)*4
    attrs=((0,),(1,),(2,),(3,))
    t=(attrs,tuple(dict.fromkeys(row,(0,))for row in R))
    for ids in ((1,0,0,0),(1,0,3,2)):
        w=(attrs,tuple(dict.fromkeys(row,(z,))for row,z in zip(L,ids)))
        args=L,R,a,a,u,a,0,w,t
        assert close(*args)
        assert bool(close(*args,True))==(ids[2]==3)
    print('PASS',500,yes,no,cut,strict,2)
if __name__=='__main__':run()
