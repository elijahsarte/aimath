"""OpenAI Codex. Direct checks of signed aggregate stub arithmetic."""
from corner_stubs import attain,scalars,powers
from random import Random
from itertools import combinations

def run():
    rng=Random(14)
    for _ in range(600):
        lo=tuple(rng.randrange(9**3)for i in range(4))
        hi=tuple(rng.randrange(9**3)for i in range(9))
        a=rng.randrange(len(lo)+1)
        b=rng.randrange(len(hi)+1)
        direct={sum(x+y)for x in combinations(lo,a)for y in combinations(hi,b)}
        assert direct==attain(lo,hi,a,b)
    for _ in range(1000):
        letters=(0,1,1,2,2) if rng.randrange(2) else (0,1,1,2,3)
        s=(-1,-1,-1,1,1)
        weights=tuple(v*9**h for v,h in zip(s,letters))
        d=[rng.randrange(5)for i in s]
        pos=[rng.randrange(t+1)for t in d]
        p=[rng.randrange(5)for i in s]
        S=[(x if t==1 else a-x)-v for x,t,a,v in zip(pos,s,d,p)]
        start=-sum(t*n for t,n in zip(weights,d)if t<0)
        offset=start+sum(t*z for t,z in zip(weights,S))
        value,=scalars(weights,1<<sum(v*f for v,f in zip(p,powers)))
        assert offset+value==sum(x*9**h for x,h in zip(pos,letters))
    print('PASS',600,1000)

if __name__=='__main__':run()
