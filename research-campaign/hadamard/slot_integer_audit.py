"""OpenAI Codex. Compare kernel targets to directly constructed signed graphs."""
from random import Random
from itertools import product
from slot_integer import compatible,kernel,prune

def check():
    assert __debug__
    rng=Random(1119)
    yes=no=0
    for _ in range(500):
        rows=tuple(set(rng.randrange(-5,6)for k in range(rng.randrange(1,5)))
                   for i in range(rng.randrange(1,7)))
        target=rng.randrange(-10,11)
        choices=[z for z in product(*rows)if sum(z)==target]
        expected=tuple(map(set,zip(*choices)))if choices else None
        assert compatible(rows,target)==expected
        yes+=bool(expected)
        no+=not expected
    count=extra=0
    for _ in range(300):
        n=rng.randrange(3,8)
        signs=[]
        for trial in range(5000):
            row=sum(1<<k for k in rng.sample(range(23),13))
            if all((row&z).bit_count()in(7,8)for z in signs):signs.append(row)
            if len(signs)==n:break
        assert len(signs)==n
        graph=[[j for j,z in enumerate(signs)if (x&z).bit_count()==8]for x in signs]
        degree=tuple(map(len,graph))
        width=rng.randrange(1,7)
        attrs=tuple(tuple(rng.randrange(-9,10)for k in range(width))for i in signs)
        heads=tuple(x&31 for x in signs)
        cols=tuple((sum((x>>j&1)<<k for k,x in enumerate(signs)),)for j in range(5,23))
        domains=tuple((x>>5,)for x in signs)
        wants=tuple({x>>5:tuple(sum(attrs[j][k]for j in graph[i])for k in range(width))}
                    for i,x in enumerate(signs))
        K=kernel(attrs,heads,cols)
        U=[(1,)+a for a in attrs]
        direct={(i,j):sum(U[v][i]*U[t][j] for v in range(n)for t in graph[v])
                for i,j in product(range(width+1),repeat=2)}
        assert K==direct
        assert prune(domains,degree,(attrs,wants),K)==domains
        more=tuple((z,z^3)if z%4 in (1,2)else (z,)for (z,)in cols)
        H=kernel(attrs,heads,more)
        assert H and (0,0)in H and all(direct[k]==v for k,v in H.items())
        assert prune(domains,degree,(attrs,wants),H)==domains
        count+=len(direct)
        extra+=len(H)
    # Every row option has the right residue in both systems, but the
    # target cannot be achieved over the integers because the gap is six.
    assert compatible(({0,12},{0,24}),6) is None
    for p in (2,3):
        assert compatible(({0%p,12%p},{0%p,24%p}),6%p)
    print('PASS',yes,no,300,count,extra,1)

if __name__=='__main__':check()
