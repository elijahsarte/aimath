"""OpenAI Codex. Five local donors and a switchable seventh receipt."""
from itertools import permutations, product
from collections import Counter
from functools import lru_cache

def patterns(p=(),n=0):
    if len(p)==10:
        yield p
        return
    for a in range(n+1):
        if len(p)%2 and a==p[-1]: continue
        yield from patterns(p+(a,),max(n,a+1))
def solve(p):
    y=[set(p[i:i+2]) for i in range(0,10,2)]
    out=[{p[i] for i in range(k,10,2)} for k in range(2)]
    @lru_cache(None)
    def send(available,taken,targets):
        if not targets:return True
        for i in available:
            for x in y[i]&out[targets[0]]-taken:
                if send(available-{i},taken|{x},targets[1:]):return True
        return False
    allrows=frozenset(range(5))
    if send(allrows,frozenset(),(0,0,1,1,1)):return 1
    def fill(k):
        for i in allrows:
            if i//2==k:continue
            for x in y[i]&(y[2*k]|(y[2*k+1] if k<2 else set())):
                yield i,x
    for k in range(3):
        for i,x in fill(k):
            rem=allrows-{i,k*2,k*2+1}
            if send(rem,frozenset([x]),(0,0) if k<2 else (0,0,0)) or send(rem,frozenset([x]),(1,1,1)):return 2
            for j in range(k):
                for u,v in fill(j):
                    if i//2!=j and u in rem and u//2!=j and x!=v:return 3
    return 0

def check():
    counts=Counter()
    residual=[]
    for p in patterns():
        mode=solve(p)
        counts[mode]+=1
        if not mode:
            residual.append(''.join(map(str,p)))
    assert counts=={1:31025,2:12440,3:332,0:36}
    print(counts)
    both=extensions=0
    for code in residual:
        p=tuple(map(int,code))
        if solve(tuple(p[i^1] for i in range(10))):
            continue
        both+=1
        for i in range(max(p)+2):
            for j in range(max(*p,i)+2):
                if i==j:
                    continue
                t=p+(i,j)
                extensions+=1
                assert any(solve(tuple(t[4*a+2*b+(c^f)]
                    for a in perm for b in ([0,1] if a!=perm[-1] else [d])
                    for c in [0,1])) for perm in permutations(range(3))
                    for d,f in product(range(2),repeat=2)),t
    assert both==12
    print('both orientations',both,'sixth-row extensions',extensions)

if __name__=='__main__':
    assert __debug__
    check()
