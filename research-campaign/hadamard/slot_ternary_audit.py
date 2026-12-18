"""OpenAI Codex. Exhaustive scalar affine sums and valid sign-graph controls."""
from random import Random
from itertools import product
from slot_ternary import support,pack,system
from slot_arc_pair import close

def check():
    assert __debug__
    rng=Random(801)
    yes=no=0
    for _ in range(500):
        n=rng.randrange(2,8)
        def word():return tuple(rng.randrange(3)for i in range(n))
        groups=[[word()for j in range(rng.randrange(1,4))]for i in range(rng.randrange(2,5))]
        edges=[word()for j in range(rng.randrange(3))]
        def add(x,y):return tuple((a+b)%3 for a,b in zip(x,y))
        def scale(x,c):return tuple((a*c)%3 for a in x)
        options=[{scale(w,c)for c in range(3)}for w in edges]
        choices=[]
        for g in groups:
            basis=set()
            for coeff in product(range(3),repeat=len(g)):
                if sum(coeff)%3!=1:continue
                v=(0,)*n
                for c,z in zip(coeff,g):v=add(v,scale(z,c))
                basis.add(v)
            choices.append(basis)
        exact=[]
        for i,g in enumerate(groups):
            possible={(0,)*n}
            for terms in options+choices[:i]+choices[i+1:]:
                possible={add(x,y)for x in possible for y in terms}
            exact.append(tuple(k for k,x in enumerate(g)if scale(x,-1)in possible))
        picked=support([{k:pack(x)for k,x in enumerate(g)}for g in groups],list(map(pack,edges)))
        assert picked==(tuple(exact)if all(exact)else None)
        yes+=bool(picked)
        no+=not picked
    for _ in range(300):
        n,m=rng.randrange(2,9),rng.randrange(2,9)
        L=tuple((rng.randrange(1<<m),)for i in range(n))
        R=tuple((sum((x>>j&1)<<i for i,(x,)in enumerate(L)),)for j in range(m))
        def axis(rows):
            width=rng.randrange(1,7)
            U=tuple(tuple(rng.randrange(-11,12)for j in range(width))for i in rows)
            adj=[set()for i in rows]
            for i in range(len(rows)):
                for j in range(i):
                    if rng.randrange(2):adj[i].add(j);adj[j].add(i)
            V=tuple({x:tuple(sum(U[j][k]for j in adj[i])for k in range(width))}
                    for i,(x,)in enumerate(rows))
            bounds={(i,x):(0,sum(1<<j for j in adj[i]))for i,(x,)in enumerate(rows)}
            return tuple(map(len,adj)),(U,V),bounds
        d,w,a=axis(L)
        e,t,b=axis(R)
        assert support(*system(L,R,d,w,e,t,a,b))==L+R
    L=((1,2,4,8),)*6
    R=(tuple(range(64)),)*4
    attrs=((0,),)*2+((1,),)*4
    w=attrs,tuple(dict.fromkeys(row,(1-v[0],))for row,v in zip(L,attrs))
    t=((0,),)*4,tuple(dict.fromkeys(row,(0,))for row in R)
    args=L,R,(0,)*6,(0,)*4,(1,)*6,(0,)*4,0,w,t
    assert close(*args,2) and close(*args,3) is None
    print('PASS',yes,no,300,1)

if __name__=='__main__':check()
