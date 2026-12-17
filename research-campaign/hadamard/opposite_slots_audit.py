"""OpenAI Codex. Compare signed capacity packing to exhaustive labeled assignments."""
from opposite_slots import selections,fit
from itertools import combinations,product
from random import Random

def run():
    rng=Random(39)
    yes=no=0
    for trial in range(800):
        cols=tuple(sorted(rng.choices((3,5,7,13,25),k=6)))
        sign=rng.choice((-1,1))
        cap=tuple((2*m.bit_count()-3+sign)//2 for m in cols)
        keys=sorted(set(cols))
        available=tuple(cols.count(m)*cap[cols.index(m)]for m in keys)
        bins=[]
        direct=[]
        for j in range(rng.randrange(2,5)):
            k=rng.randrange(1,4)
            def totals(indices):
                return tuple(sum(cols[r]>>h&1 for r in indices)for h in range(5))
            want=totals(rng.sample(range(6),k))
            opts=[t for t in combinations(range(6),k) if totals(t)==want]
            direct.append(opts)
            compressed=selections(cols,k,want)
            assert set(compressed)=={tuple(sum(cols[r]==m for r in u)for m in keys)for u in opts}
            bins.append(compressed)
        oracle=any(all(sum(r in v for v in solution)<=k for r,k in enumerate(cap))
                   for solution in product(*direct))
        assert oracle==fit(available,bins)
        yes+=oracle
        no+=not oracle
    assert yes and no
    print('PASS',yes,no)

if __name__=='__main__':run()
