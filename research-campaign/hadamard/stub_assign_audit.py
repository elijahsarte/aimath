"""OpenAI Codex. Compare mask assignment against direct permutations."""
from stub_assign import digits,match
from random import Random
from itertools import permutations,product

def run():
    rng=Random(914)
    yes=no=0
    for trial in range(300):
        lo=tuple(rng.choice((0,1,9,82))for _ in range(3))
        hi=tuple(rng.choice((0,1,10,81,730))for _ in range(4))
        masks=tuple(sum(1<<j for j in rng.sample(range(5),d))for d in (2,2,2,3,3,3,3))
        def measure(ms):
            return tuple((0,0)+digits(sum(a for a,m in zip(lo+hi,ms)if m>>j&1))for j in range(5))
        W=measure(masks)
        if trial%2:W=W[::-1]
        direct=any(measure(x+y)==W for x,y in product(permutations(masks[:3]),permutations(masks[3:])))
        assert match(lo,hi,W,tuple(sorted(masks)))==direct
        yes+=direct
        no+=not direct
    assert yes and no
    print('PASS',yes,no)

if __name__=='__main__':run()
