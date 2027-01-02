"""OpenAI Codex. Dual degree refinements with forced least remaining stub."""
from dual27 import profiles,compression,signature,patterns,Counter,lru_cache,label
from itertools import combinations_with_replacement, product
from math import prod


@lru_cache(None)
def lists(D,i,counts):
    order=sorted((j for j,c in enumerate(counts) if c),key=counts.__getitem__)
    opts=[r for r in combinations_with_replacement(range(len(order)),i)
          if all(r.count(k)<=D[order[k]]-(i==order[k]) for k in set(r))]
    def gen(t,start,rem):
        if not t:
            assert not any(rem)
            yield ()
            return
        first=next(k for k,y in enumerate(rem) if y)
        for h in range(start,len(opts)):
            r=opts[h]
            if r[0]>first:break
            if r[0]!=first:continue
            c=list(rem)
            for k in r:c[k]-=1
            if min(c)<0:continue
            for tail in gen(t-1,h,c):
                yield (tuple(order[k]for k in r),)+tail
    if not i:return [((),)*D[0]]
    return list(gen(D[i],0,[counts[j]for j in order]))


def matrices(D):
    for pattern in patterns([(t,i,0,0)for i,t in enumerate(D)]):
        L=[[0]*len(D) for _ in D]
        for i,j,a in pattern:
            L[i][j]+=a;L[j][i]+=a
        sig=signature(D,L)
        energy=sum(i*label(i)*n for i,n in enumerate(D))
        if sig[0]!=142+2*(20+energy):continue
        if compression(D,L):yield sig,L

if __name__=='__main__':
    for D in profiles:
        q=[prod(len(lists(D,i,tuple(row))) for i,row in enumerate(L)) for _,L in matrices(D)]
        print(D,len(q),sum(q),max(q),flush=True)
