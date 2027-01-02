"""OpenAI Codex. Four-stub price plus a complete exceptional component."""
from functools import lru_cache
from itertools import combinations,product
from random import Random
from price_cut import solve

pattern=(3,3,3,1,3,3)
exception=((0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(4,5))

def four(q,d):
    assert list(q)==sorted(q) and len(q)==len(d) and all(0<=t<=3 for t in d)
    items=[(x,t) for x,t in zip(q,d) if t]
    q=tuple(x for x,t in items)
    d=tuple(t for x,t in items)
    n=len(q)
    @lru_cache(None)
    def price(j,state):
        if j==n:return None if state else 0
        options=[]
        if not state and d[j:j+6] in (pattern,pattern[::-1]):
            tail=price(j+6,())
            if tail is not None:
                x=q[j:j+6]
                if d[j:j+6]!=pattern:x=x[::-1]
                options.append(tail+sum((x[a]-x[b])**2 for a,b in exception))
        labels=set(state)
        for k in range(min(d[j],len(labels))+1):
            if len(state)+d[j]-2*k>4:continue
            for chosen in combinations(labels,k):
                u=list(state)
                for i in chosen:u.remove(i)
                new=tuple(u)+(j,)*(d[j]-k)
                if any(new.count(i)>n-j-1 for i in set(new)):continue
                tail=price(j+1,new)
                if tail is not None:
                    options.append(tail+sum((q[i]-q[j])**2 for i in chosen))
        return min(options,default=None)
    return price(0,())

def audit():
    assert __debug__
    rng=Random(30)
    tested=0
    for n in range(1,7):
        q=sorted(rng.randrange(-4,5) for _ in range(n))
        for d in product((1,2,3),repeat=n):
            assert four(q,d)==solve(q,d)
            tested+=1
    for trial in range(100):
        n=rng.randint(7,11)
        q=sorted(rng.randrange(-40,41) for _ in range(n))
        d=[rng.randint(0,3) for _ in q]
        if trial%2:
            j=rng.randint(0,n-6)
            d[j:j+6]=pattern if trial%4==1 else pattern[::-1]
        assert four(q,d)==solve(q,d)
        tested+=1
    q=(-30,0,1,2,3,4)
    for d,x in [(pattern,q),(pattern[::-1],tuple(-z for z in q[::-1]))]:
        for k in (1,2):
            y=tuple(z+100*j for j in range(k) for z in x)
            assert four(y,d*k)==solve(y,d*k)==2924*k
            assert solve(y,d*k,4)>2924*k
            tested+=1
    print('PASS',tested)
if __name__=='__main__':audit()
