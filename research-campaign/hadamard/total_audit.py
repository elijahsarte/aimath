"""OpenAI Codex. Check the five-column sum test against direct products."""
from corner_total import joined,wide
from itertools import product,combinations
from random import Random

def run():
    rng=Random(914)
    yes=no=0
    for trial in range(300):
        lo=tuple(9**rng.randrange(4) for _ in range(3))
        hi=tuple(9**rng.randrange(4) for _ in range(5))
        masks=[rng.sample(range(5),2)for x in lo]+[rng.sample(range(5),3)for x in hi]
        queries=[]
        domains=[]
        for j in range(5):
            a=sum(j in r for r in masks[:3])
            b=sum(j in r for r in masks[3:])
            valid={sum(x+y)for x in combinations(lo,a)for y in combinations(hi,b)}
            sample=set(rng.sample(sorted(valid),min(1 if trial%2 else 3,len(valid))))
            if trial%2==0:sample.add(sum(x for x,s in zip(lo+hi,masks)if j in s))
            domains.append(sample)
            queries.append((a,b,tuple(sorted(sample|{9**4-1}))))
        encoded=2*wide(sum(lo))+3*wide(sum(hi))
        target=[2*(sum(lo)//9**h%9)+3*(sum(hi)//9**h%9)for h in range(4)]
        direct=any(all(sum(x//9**h%9 for x in row)==target[h]for h in range(4))for row in product(*domains))
        assert joined(queries,lo,hi,encoded)==direct
        yes+=direct
        no+=not direct
    assert yes and no
    print('PASS',yes,no)

if __name__=='__main__':run()
