"""OpenAI Codex. Independent margins, masked subset and paired propagation oracles."""
from random import Random
from slot_arc_walk import sums,transpose_demands
from slot_arc_pair import close
from corner_transfer import pairs

def run():
    assert __debug__
    rng=Random(201)
    for _ in range(500):
        n=rng.randrange(2,10)
        a=tuple((rng.randrange(18),rng.randrange(2),rng.randrange(2))for _ in range(n))
        e=rng.randrange(1<<n)
        f=e&rng.randrange(1<<n)
        d=rng.randrange(n+1)
        expected={tuple(sum(r[j] for i,r in enumerate(a)if z>>i&1) for j in range(3))
                  for z in range(1<<n) if z.bit_count()==d and f&z==f and e&z==z}
        assert sums(a,d,f,e)==expected
    good=bad=0
    for _ in range(500):
        sign=lambda:rng.choice((-1,1))
        exc=tuple((sign(),2)for i in range(5))
        X=tuple(tuple(sign()for j in range(5))for _ in range(5))
        A=tuple(rng.randrange(2)for p in pairs)
        nbr=[set()for i in range(5)]
        for (i,j),b in zip(pairs,A):
            if b:nbr[i].add(j);nbr[j].add(i)
        for S in nbr:
            if len(S)%2:S.add(rng.randrange(5,10))
        h=tuple(rng.randrange(10) for i in range(10))
        rows=tuple((0,(),(),h[k],tuple(i for i,S in enumerate(nbr)if k in S))for k in range(5,10))
        y=tuple(rng.randrange(-10,20)for i in range(5))
        m=rng.choice((7,15))
        q=rng.randrange(4)
        n=2*m.bit_count()-3-q.bit_count()
        z=rng.randrange(32)
        col=tuple(s*(2*(m>>i&1)-1)for i,(s,d)in enumerate(exc))+tuple(2*(z>>i&1)-1 for i in range(5))
        a,w=transpose_demands(exc,X,A,h[:5],65,y,((m,0,q),),rows,((z,),))
        if n<0:assert not w[0];continue
        residual=sum(t*v for t,v in zip(col,h))+5-sum(v for i,v in enumerate(y)if q>>i&1)
        wants=[]
        for i,(s,d)in enumerate(exc):
            left=sum(col[j]for j in nbr[i])
            right=sum(s*x for j,x in enumerate(X[i])if q>>j&1)
            ok=[k for k in range(n+1)if left-right-s*(2*k-n)==-s]
            if not ok:break
            wants.append(ok[0])
        if len(wants)==5:
            assert w[0][z]==(residual,*wants)
            good+=1
        else:
            assert not w[0]
            bad+=1
    assert good and bad
    # Identity tails of order three force no positive intersections.
    eye=((1,),(2,),(4,))
    deg=(0,)*3
    attrs=((1,),(2,),(3,))
    for b in (0,1):
        targets=tuple({1<<i:(b if i==1 else 0,)}for i in range(3))
        assert bool(close(eye,eye,deg,deg,deg,deg,0,None,(attrs,targets)))==(b==0)
    print('PASS',500,good,bad,2)
if __name__=='__main__':run()
