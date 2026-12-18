"""OpenAI Codex. Exact edge products on signed residual graphs."""
from functools import lru_cache
from collections import Counter
from isolated_corner import internal,across

def targets(extra,exc,n):
    # Each pair in lo or hi stores attachment code and neighbor degree sum.
    head,dot,lo,hi=extra
    d=tuple(k for _,k in exc)+(1,)*n+(3,)*(18-n)
    h=head+tuple(y for _,y in lo+hi)
    assert len(d)==len(h)==23 and len(lo)==n and sum(d)==60
    assert sum(h)==sum(k*k for k in d)
    return (12*sum(a*b for a,b in zip(d,h))+2*sum(z*z for z in h)
            -60*sum(h)-60*dot+2*dot*dot)

def groups(values):
    return tuple(sorted((a,b,n) for (a,b),n in Counter(values).items() if b))

def choose(pool,k,rest=(),amount=0):
    if not k:
        yield tuple(sorted(rest+pool)),amount
        return
    if not pool or sum(n for _,_,n in pool)<k:return
    a,b,n=pool[0]
    for u in range(min(n,k)+1):
        tail=rest
        if n>u:tail+=((a,b,n-u),)
        if b>1 and u:tail+=((a,b-1,u),)
        yield from choose(pool[1:],k-u,tail,amount+a*u)

def flattened(data):
    return tuple(k for x,k,n in data for _ in range(n))

def canonical(data):
    return groups((a,b)for a,b,n in data for _ in range(n))

def remove(data):
    # Pick the least frequent weight, then highest degree at this weight.
    a,b,n=min(data,key=lambda r:(r[2],-r[1]))
    return a,b,tuple((x,y,t-((x,y)==(a,b)))for x,y,t in data
                     if (x,y)!=(a,b) or n>1)

@lru_cache(32768)
def simple(data):
    if not data:return frozenset([0])
    if not internal((0,)*5+flattened(data)):return frozenset()
    z=data[0][0]
    if all(x==z for x,_,_ in data):
        return frozenset([sum(flattened(data))//2*z*z])
    a,b,left=remove(data)
    return frozenset(a*s+u for tail,s in choose(left,b) for u in simple(canonical(tail)))

@lru_cache(32768)
def bip(left,right):
    if not left or not right:
        return frozenset([0]) if not left and not right else frozenset()
    if not across((0,)*5+flattened(left),(0,)*5+flattened(right)):return frozenset()
    z=left[0][0]
    if all(x==z for x,_,_ in left):
        return frozenset([z*sum(a*b*n for a,b,n in right)])
    if all(x==right[0][0] for x,_,_ in right):return bip(right,left)
    a,b,rest=remove(left)
    return frozenset(a*s+u for tail,s in choose(right,b)for u in bip(rest,canonical(tail)))

def hit(values,split,target):
    # values are (sign,weight,remaining negative slots,remaining positive slots).
    def pick(side,other):
        return groups((r[1],r[2+other])for r in values if r[0]==side)
    L=simple(pick(0,0))
    if not split:return target in L
    if not L:return False
    H=simple(pick(1,1))
    if not H:return False
    P=bip(pick(0,1),pick(1,0))
    X,Y,Z=sorted((L,H,P),key=len)
    return any(target-x-y in Z for x in X for y in Y)

@lru_cache(4096)
def residual(extra,exc,n,c,B):
    from paired_corner import signed,pairs
    y=tuple(1+23*s+3*b+4*q for (s,b),q in zip(c,signed(c,B)))
    return targets(extra,exc,n)-sum(y[i]*y[j] for (i,j),edge in zip(pairs,B)if edge),y
