"""OpenAI Codex. Compare individual incidence realization with a Cartesian oracle."""
from stub_exact import realize,allocate,digits
from random import Random
from itertools import product,permutations

def run():
    rng=Random(718)
    yes=no=0
    for trial in range(240):
        exc=((-1,2),(-1,4),(-1,4),(1,2),(1,2))
        lo=tuple(rng.choice((0,1,9,81)) for i in range(2))
        hi=tuple(rng.choice((0,1,9,81,18,162,10,90,91)) for i in range(3))
        masks=tuple(sum(1<<i for i in rng.sample(range(5),d)) for d in (2,2,3,3,3))
        def options(x):
            return [tuple(i for i in range(5) if m>>i&1) for m in range(32)
                    if (m&1,(m&6).bit_count(),(m&24).bit_count(),0)==digits(x)]
        for x in lo+hi:assert set(options(x))==set(allocate(exc,x))
        def calc(order,rows):
            base=tuple(sum(i in z for z in rows) for i in range(5))
            leaf=tuple(sum(i in z for z in rows[:2]) for i in range(5))
            T=tuple(tuple(sum(m>>j&1 for z,m in zip(rows,order)if i in z)
                          for j in range(5))for i in range(5))
            return base,leaf,T
        base,leaf,T=calc(masks,[rng.choice(options(x))for x in lo+hi])
        if trial%2:T=T[::-1]
        direct=any(calc(a+b,z)==(base,leaf,T)for a in permutations(masks[:2])
                   for b in permutations(masks[2:]) for z in product(*(options(x) for x in lo+hi)))
        assert realize(exc,base,leaf,lo,hi,tuple(sorted(masks)),T)==direct
        yes+=direct
        no+=not direct
    assert yes and no
    print('PASS',yes,no)
if __name__=='__main__':run()
