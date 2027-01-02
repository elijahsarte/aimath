"""OpenAI Codex. Compare quota intervals with direct subset DP."""
from collections import Counter
from five_three import partitions

def check(p):
    k=len(p)//2
    u,v=(sum(1<<i for i in set(p[j::2])) for j in range(2))
    masks=[(1<<x)|(1<<y) for x,y in zip(p[::2],p[1::2])]
    # Track the set of achievable A counts as a bitset for each used site set.
    dp={0:1}
    for m in masks:
        nxt={}
        for used,bits in dp.items():
            free=m & ~used
            while free:
                r=free & -free
                free-=r
                w=used|r
                nxt[w]=nxt.get(w,0) | (bits<<1 if r&u else 0) | (bits if r&v else 0)
        dp=nxt
    actual=0
    for bits in dp.values():
        actual|=bits
    a=b=0
    unions=[0]
    for m in masks:
        unions.extend([x|m for x in unions])
    for s,x in enumerate(unions):
        n=s.bit_count()
        if n>x.bit_count():
            assert not actual
            return 'Hall'
        a=max(a,n-(x&u).bit_count())
        b=max(b,n-(x&v).bit_count())
    assert a+b<=k and actual==(1<<(k-a+1))-(1<<b)
    return 'balanced' if actual & (1<<((k+1)//2)) else 'quota'

if __name__=='__main__':
    assert __debug__
    for k in range(1,7):
        print(k,Counter(map(check,partitions(n=k))),flush=True)
