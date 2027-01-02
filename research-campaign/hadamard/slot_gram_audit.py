"""OpenAI Codex. Signed products by direct bit pairs and explicit matrices."""
from itertools import combinations
from random import Random
from slot_ternary import pack,prune
from slot_gram import products,narrow

def check():
    assert __debug__
    rng=Random(929)
    data=0
    for n in range(1,12):
        for z in range(1<<n):
            row=[2*(z>>i&1)-1 for i in range(n)]
            assert products(z,n)==pack(row[i]*row[j]for i,j in combinations(range(n),2))
            data+=1
    strict=0
    for k in range(300):
        n=18 if k<20 else 6
        bits=tuple(rng.randrange(1<<n)for i in range(n))
        cols=tuple(sum((x>>j&1)<<i for i,x in enumerate(bits))for j in range(n))
        def axis(masks):
            heads=[]
            for z in masks:
                h=rng.randrange(16)
                heads.append(h|((1-(z.bit_count()+h.bit_count())%2)<<4))
            signs=[tuple(2*(x>>j&1)-1 for j in range(n+5))for x in
                   (m*32+h for m,h in zip(masks,heads))]
            adj=[[0 if i==j else (1+sum(a*b for a,b in zip(x,y)))//4
                  for j,y in enumerate(signs)]for i,x in enumerate(signs)]
            deg=tuple(map(sum,adj))
            attrs=tuple((0,)if k%2 else (rng.randrange(5),)for x in masks)
            wants=tuple({m:(sum(a*b[0]for a,b in zip(row,attrs)),)}for m,row in zip(masks,adj))
            return tuple((x,)for x in masks),heads,deg,(attrs,wants)
        L,A,d,w=axis(bits)
        R,B,e,v=axis(cols)
        assert narrow(L,R,A,B,d,e,w,v)==(L,R)
        fake=(d[0]+1,)+d[1:]
        assert narrow(L,R,A,B,fake,e,w,v)is None
        strict+=prune(L,R,fake,w,e,v)is not None
    assert strict>=150
    print('PASS',data,300,300,strict)

if __name__=='__main__':check()
