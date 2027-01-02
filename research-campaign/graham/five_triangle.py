"""OpenAI Codex. Complete move enumeration on the isolated three-arm core."""
from functools import lru_cache
from itertools import combinations

def core():
    return tuple(combinations(range(3),2))+tuple((i,min(i+3,9)) for i in range(9))

def solve(n,edges,start,goal):
    assert len(start)==n and min(start)>=0
    adj=[set() for _ in range(n)]
    for u,v in edges:
        assert 0<=u<v<n and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    @lru_cache(None)
    def visit(s):
        if s[goal]:return True
        for i,k in enumerate(s):
            if k<2:continue
            for j in adj[i]:
                t=list(s)
                t[i]-=2
                t[j]+=1
                if visit(tuple(t)):return True
        return False
    result=visit(start),visit.cache_info().misses
    visit.cache_clear()
    return result

def check():
    edges=core()
    prism=edges+tuple((10+i,10+j) for i,j in edges)+tuple((i,i+10) for i in range(10))
    start=(5,5,3,1,1,1,0,0,0,0,0,0,1,1,1,1,0,0,0,0)
    assert sum(start)==20
    ok,count=solve(20,prism,start,19)
    assert not ok and count==551662
    print('prism',count)
    for k in range(4):
        base=(1+2*k,7-2*k,1,0,0,1,0,0,0,0)
        assert sum(base)==10
        ok,n=solve(10,edges,base,9)
        assert not ok
        print('base',k,n)

if __name__=='__main__':
    assert __debug__
    check()
