"""OpenAI Codex. Direct mask permutation and individual attachment oracle."""
from random import Random
from itertools import permutations,product
from slot_joint import joint

def run():
    assert __debug__
    rng=Random(707)
    exc=((-1,2),(-1,2),(1,0),(1,4),(1,4))
    keys=tuple(dict.fromkeys(exc))
    yes=no=0
    for trial in range(100):
        vals=[]
        choices=[]
        for k in range(6):
            group=rng.choice((0,2,None))
            vals.append((0 if group is None else 9**group,rng.randrange(1,11)))
            choices.append([None]if group is None else [i for i,g in enumerate(exc)if g==keys[group]])
        masks=tuple(rng.choice((3,5,6,12))for _ in range(3))+tuple(rng.choice((7,11,19,21))for _ in range(3))
        extra=tuple(vals[:3]),tuple(vals[3:])
        seen=set()
        for m1 in permutations(masks[:3]):
            for m2 in permutations(masks[3:]):
                m=m1+m2
                demand=tuple(tuple(sum(pair[k] for pair,x in zip(vals,m)if x>>j&1)
                                    for k in range(2))for j in range(5))
                for a in product(*choices):
                    base=tuple(a.count(i)for i in range(5))
                    leaf=tuple(a[:3].count(i)for i in range(5))
                    D=tuple(tuple(sum(x>>j&1 for x,u in zip(m,a)if u==i)for j in range(5))for i in range(5))
                    seen.add((base,leaf,D,demand))
        base,leaf,D,demand=rng.choice(sorted(seen))
        for _,_,E,w in rng.sample(sorted(seen),min(5,len(seen))):
            for q,z in ((D,w),(E,demand)):
                ok=joint(exc,base,leaf,extra,masks,q,z)
                assert ok==((base,leaf,q,z)in seen)
                yes+=ok
                no+=not ok
        assert joint(exc,base,leaf,extra,masks,D,demand)
    print('PASS',yes,no,100)

if __name__=='__main__':run()
