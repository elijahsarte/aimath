"""OpenAI Codex. Test both Gram projections against directly formed matrices."""
from random import Random
from slot_quadratic import equations,narrow,express

def audit():
    assert __debug__
    rng=Random(1062)
    assert express(((2,0),(0,2)),(1,1))==(2,(1,1))
    assert express(((2,2),(1,1)),(1,2))is None
    tested=bad=0
    for _ in range(100):
        n=18
        bits=tuple(rng.randrange(1<<n)for i in range(n))
        cols=tuple(sum((x>>j&1)<<k for k,x in enumerate(bits))for j in range(n))
        def heads(rows):
            out=[]
            for x in rows:
                low=rng.randrange(16)
                out.append(low|(1-(low.bit_count()+x.bit_count())%2)<<4)
            return tuple(out)
        a,b=heads(bits),heads(cols)
        def graph(rows,h):
            full=[x*32+y for x,y in zip(rows,h)]
            return [[6-(x^y).bit_count()//2-6*(i==j)for i,x in enumerate(full)]
                    for j,y in enumerate(full)]
        A=graph(bits,a)
        B=graph(cols,b)
        U=[(1,)*n]+[tuple(rng.randrange(-4,5)for i in range(n))for j in range(3)]
        V=[tuple(2*sum((2*(z>>i&1)-1)*x for i,x in enumerate(row))for z in cols)for row in U[:3]]
        def axis(rows,G,w):
            attrs=tuple(zip(*w))
            wants=tuple({x:tuple(sum(z*v for z,v in zip(row,u))for u in w)}for x,row in zip(rows,G))
            return tuple(map(sum,G)),(attrs,wants)
        d,first=axis(bits,A,U[1:])
        e,second=axis(cols,B,V)
        L=tuple((x,)for x in bits)
        R=tuple((x,)for x in cols)
        args=L,R,a,b,d,e,first,second
        for maps,target in equations(*args):
            assert sum(m[x]for m,x in zip(maps,bits+cols))==target
            tested+=1
        assert narrow(*args)==(L,R)
        attrs,wants=second
        fake=tuple({x:tuple(y+int(k==0 and j==0)for j,y in enumerate(m[x]))}
                   for k,(x,m)in enumerate(zip(cols,wants)))
        if narrow(*args[:-1],(attrs,fake))is None:bad+=1
    assert tested>=900 and bad>90
    print('PASS',tested,bad,2)

if __name__=='__main__':audit()
