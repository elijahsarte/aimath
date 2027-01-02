"""OpenAI Codex. Exhaustive comparison over the nonfield Z/4."""
from itertools import product
from random import Random
from slot_mod4 import feasible,pack,extend,reduce_word,narrow

def check():
    assert __debug__
    rng=Random(819)
    yes=no=0
    for _ in range(500):
        n=rng.randrange(1,6)
        def word():return tuple(rng.randrange(4)for i in range(n))
        groups=[[word()for j in range(rng.randrange(1,4))]for i in range(rng.randrange(2,5))]
        edges=[word()for j in range(rng.randrange(3))]
        def add(x,y):return tuple((a+b)%4 for a,b in zip(x,y))
        def scale(x,c):return tuple(a*c%4 for a in x)
        options=[{scale(w,c)for c in range(4)}for w in edges]
        choices=[]
        for g in groups:
            basis=set()
            for coeff in product(range(4),repeat=len(g)):
                if sum(coeff)%4!=1:continue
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
        picked=feasible([{k:pack(x)for k,x in enumerate(g)}for g in groups],list(map(pack,edges)))
        assert picked==(tuple(exact)if all(exact)else None)
        yes+=bool(picked)
        no+=not picked
    # Annihilator and replacement of an old even pivot.
    B={}
    extend(B,[pack([1,2])])
    assert reduce_word(B,pack([2,0]))==(0,0)
    assert reduce_word(B,pack([1,0]))!=(0,0)
    extend(B,[pack([0,1])])
    assert reduce_word(B,pack([1,0]))==(0,0)
    for k in range(300):
        n,m=rng.randrange(2,9),rng.randrange(2,9)
        bits=tuple(rng.randrange(1<<m)for i in range(n))
        cols=tuple(sum((x>>j&1)<<i for i,x in enumerate(bits))for j in range(m))
        threshold=rng.randrange(1,7)
        def axis(masks):
            heads=tuple(rng.randrange(32)for x in masks)
            full=[x*32+y for x,y in zip(masks,heads)]
            vals=[[int(i!=j)*((x&y).bit_count()-threshold)for i,x in enumerate(full)]
                  for j,y in enumerate(full)]
            U=tuple((rng.randrange(7),rng.randrange(-5,6))for x in masks)
            walk=tuple({z:tuple(sum(a*b[j]for a,b in zip(row,U))for j in range(2))}
                       for row,z in zip(vals,masks))
            return tuple((x,)for x in masks),heads,tuple(map(sum,vals)),(U,walk)
        L,A,d,w=axis(bits)
        R,C,e,v=axis(cols)
        assert narrow(L,R,A,C,d,e,w,v,None,None,threshold)==(L,R)
        fake=(d[0]+6,)+d[1:]
        assert narrow(L,R,A,C,fake,e,w,v,None,None,threshold)is None
    print('PASS',yes,no,300,300,3)

if __name__=='__main__':check()
