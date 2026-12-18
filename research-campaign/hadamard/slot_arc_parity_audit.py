"""OpenAI Codex. Direct affine enumeration and signed degree parity tests."""
from random import Random
from itertools import product
from slot_arc_parity import filter_codes,families
from slot_arc_pair import close

def run():
    assert __debug__
    rng=Random(516)
    yes=no=0
    for _ in range(500):
        groups=[{j:rng.randrange(256)for j in range(rng.randrange(1,5))}
                for i in range(rng.randrange(2,7))]
        exact=[]
        for i,G in enumerate(groups):
            totals={0}
            for j,H in enumerate(groups):
                if i==j:continue
                expanded=set()
                for s in range(1<<len(H)):
                    if s.bit_count()%2!=1:continue
                    v=0
                    for k,x in H.items():
                        if s>>k&1:v^=x
                    expanded.add(v)
                totals={a^b for a in totals for b in expanded}
            exact.append(tuple(k for k,x in G.items()if x in totals))
        result=filter_codes(groups)
        assert result==(tuple(exact)if all(exact)else None)
        yes+=bool(result)
        no+=not result
    for _ in range(300):
        n,m=rng.randrange(2,8),rng.randrange(2,8)
        rows=tuple(rng.randrange(1<<m)for i in range(n))
        cols=tuple(sum((x>>j&1)<<k for k,x in enumerate(rows))for j in range(m))
        def walk(vals):
            l=len(vals)
            width=rng.randrange(1,7)
            attrs=tuple(tuple(rng.randrange(15)for j in range(width))for i in vals)
            adj=[set()for i in vals]
            for i in range(l):
                for j in range(i):
                    if rng.randrange(2):adj[i].add(j);adj[j].add(i)
            target=tuple({x:tuple(sum(attrs[i][k]for i in S)for k in range(width))}
                         for x,S in zip(vals,adj))
            return tuple(map(len,adj)),(attrs,target)
        F=families(tuple((x,)for x in rows),tuple((x,)for x in cols),*walk(rows),*walk(cols))
        assert filter_codes(F)
    L=((1,2,4,8),)*6
    R=(tuple(range(64)),)*4
    attrs=((0,),)*3+((1,),)*3
    w=attrs,tuple(dict.fromkeys(row,v)for row,v in zip(L,attrs))
    t=((0,),)*4,tuple(dict.fromkeys(row,(0,))for row in R)
    args=L,R,(0,)*6,(0,)*4,(1,)*6,(0,)*4,0,w,t
    assert close(*args,True)
    assert close(*args,2) is None
    print('PASS',yes,no,300,1)
if __name__=='__main__':run()
