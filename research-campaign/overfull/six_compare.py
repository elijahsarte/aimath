"""OpenAI Codex. Orbit closure and simultaneous exclusion for six cut edges."""
from six_ports import C,rows,pairs,permutation,signatures,rename
from collections import deque
from functools import cache

def bits(word):
    while word:
        low=word&-word
        yield low.bit_length()-1
        word-=low

def swappers():
    for i in range(C-1):
        p=list(range(C))
        p[i],p[i+1]=p[i+1],p[i]
        pi=permutation(rows,p)
        pj=[pairs.index(tuple(sorted((p[a],p[b])))) for a,b in pairs]
        masks=[rename(j,p) for j in range(1<<C)]
        # Merge permutations of bits with identical displacement.
        d={}
        for a,b in enumerate(pi):
            d[b-a]=d.get(b-a,0)|(1<<a)
        yield (list(d.items()),pj,masks)

def compare(pool):
    n=len(pool)
    full=(1<<n)-1
    hits=[0]*len(rows)
    meet=[0]*len(pairs)
    cost={}
    for i,(ok,x,sig) in enumerate(pool):
        for j in bits(ok):hits[j]|=1<<i
        for j in bits(x):meet[j]|=1<<i
        for item in sig:cost[item]=cost.get(item,0)|(1<<i)
    @cache
    def conflict(p,m,h):
        y=0
        for (q,k,b),word in cost.items():
            if q!=p and (m&k).bit_count()>h+b:y|=word
        return y
    @cache
    def color(ok):
        y=0
        for j in bits(ok):
            y|=hits[j]
            if y==full:break
        return full^y
    @cache
    def simple(x):
        y=0
        for j in bits(x):y|=meet[j]
        return y
    swaps=list(swappers())
    @cache
    def shift(ok,i):
        v=0
        for k,mask in swaps[i][0]:
            v|=(ok&mask)<<k if k>=0 else (ok&mask)>>(-k)
        return v
    count=0
    checks=0
    seen=set(pool)
    todo=deque(pool)
    while todo:
        ok,x,sig=todo.popleft()
        count+=1
        left=color(ok)&~simple(x)
        checks+=left.bit_count()
        if left:
            for item in sig:
                left&=~conflict(*item)
                if not left:break
            assert not left,((ok,x,sig),pool[next(bits(left))])
        for i,(_,pj,masks) in enumerate(swaps):
            other=(shift(ok,i),rename(x,pj),tuple(sorted((p,masks[m],h) for p,m,h in sig)))
            if other not in seen:
                seen.add(other)
                todo.append(other)
        if count%100000==0:print('processed',count,len(todo),flush=True)
    print('oriented',count,'second shores',n,'odd checks',checks,flush=True)
    return count,checks

if __name__=='__main__':
    assert __debug__
    assert compare(signatures())==(1247587,6598722)
