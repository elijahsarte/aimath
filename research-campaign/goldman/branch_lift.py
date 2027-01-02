"""OpenAI Codex. Brute-force comparisons for the strip tree."""
from itertools import product, combinations
from functools import lru_cache


@lru_cache(None)
def trees(n):
    if n==1:
        return ((),)
    return tuple((a,b) for j in range(1,n) for a in trees(j) for b in trees(n-j))


def paths(tree):
    yield ()
    for i,child in enumerate(tree):
        for word in paths(child):
            yield (i,)+word


def check(tree):
    words=list(paths(tree))
    n=len(words)
    choices=[]
    for r in range((n+1)//2+1):
        for ids in combinations(range(n),r):
            if all(words[j][:len(words[i])]!=words[i] for i,j in combinations(ids,2)):
                choices.append(ids)
    index={w:i for i,w in enumerate(words)}
    branches=[(i,index[w+(0,)],index[w+(1,)]) for i,w in enumerate(words)
              if w+(0,) in index]
    count=0
    for costs in product(range(3),repeat=n):
        demand=list(costs)
        for i,j,k in reversed(branches):
            demand[i]=max(demand[i],demand[j]+demand[k])
        assert demand[0]==max(sum(costs[j] for j in ids) for ids in choices)
        credit=[0]*n
        credit[0]=demand[0]
        for i,j,k in branches:
            credit[j]=demand[j]
            credit[k]=credit[i]-credit[j]
        assert all(x>=y for x,y in zip(credit,costs))
        count+=1
    return count


if __name__=='__main__':
    assert __debug__
    ledgers=0
    for m in range(1,101):
        for c in range(m+1):
            v=2*m+2*(m-1)
            e=4*m-2+2*(m-1)+c+1
            f=1+2*m-1+c+1
            assert v-e+f==2
            ledgers+=1
    systems=sum(check(t) for m in range(1,6) for t in trees(m))
    print(systems,'turn assignments and',ledgers,'sphere counts passed')
