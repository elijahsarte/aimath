"""OpenAI Codex. Audit C++ frontier thresholds on known and impossible degree vectors."""
from price_frontier import build,TemporaryDirectory,ctypes
from price_cut import solve
from itertools import combinations,product
from random import Random

def verify(test):
    rng=Random(23)
    yes=no=0
    for n in range(2,7):
        pairs=list(combinations(range(n),2))
        q=[rng.randint(-300,300)for _ in range(n)]
        costs={}
        for mask in range(1<<len(pairs)):
            d=[0]*n
            c=0
            for k,(i,j) in enumerate(pairs):
                if mask>>k&1:
                    d[i]+=1
                    d[j]+=1
                    if max(d)>3:break
                    c+=(q[i]-q[j])**2
            else:
                d=tuple(d)
                costs[d]=min(costs.get(d,c),c)
        for d in product(range(4),repeat=n):
            v=(ctypes.c_longlong*23)(*q)
            w=(ctypes.c_int*23)(*d)
            if d not in costs:
                assert not test(v,w,10**12)
                no+=1
            else:
                threshold=costs[d]
                assert test(v,w,threshold) and not test(v,w,threshold-1)
                yes+=1
    for _ in range(100):
        n=rng.randint(7,11)
        q=sorted(rng.randint(-3,3) for _ in range(n))
        d=[rng.randint(1,3) for _ in range(n)]
        c=solve(q,d)
        v=(ctypes.c_longlong*23)(*q)
        w=(ctypes.c_int*23)(*d)
        if c is None: assert not test(v,w,10**12)
        else: assert test(v,w,c) and not test(v,w,c-1)
    print('PASS',yes,no,100)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory()as tmp:
        f=build(tmp).direct
        f.argtypes=[ctypes.POINTER(ctypes.c_longlong),ctypes.POINTER(ctypes.c_int),ctypes.c_longlong]
        f.restype=ctypes.c_int
        verify(f)
