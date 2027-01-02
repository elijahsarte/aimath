"""OpenAI Codex. Direct tests of leaf-specific incidence updates."""
from corner_leaves import mix
from random import Random
from itertools import combinations

if __name__=='__main__':
    rng=Random(923)
    n=0
    for _ in range(24):
        low=tuple(rng.choice([i for i in range(32)if i.bit_count()==2])for j in range(4))
        high=tuple(rng.choice([i for i in range(32)if i.bit_count()==3])for j in range(14))
        for degree in range(5):
            for flip in (0,31):
                direct=[0]*(degree+1)
                for selected in combinations(low+high,degree):
                    h=sum(x.bit_count()==2 for x in selected)
                    code=sum(sum((x^flip)>>j&1 for x in selected)*5**j for j in range(5))
                    direct[h]|=1<<code
                for h,x in enumerate(direct):
                    assert mix(low+high,flip,degree,h)==x
                    n+=1
    print('PASS',n)
