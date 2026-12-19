"""OpenAI Codex. Eight vertices with maximum degree five and no strict seven-set."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache

edges=list(combinations(range(8),2))
idx={e:1<<i for i,e in enumerate(edges)}
inc=[sum(m for e,m in idx.items() if i in e) for i in range(8)]

def maximal(seq,m):
    forced=0
    for (i,j),bit in idx.items():
        if seq[j]<5 and all(d+(v in (i,j))>=m-14 for v,d in enumerate(seq)):
            forced|=bit
    deg=tuple(d-(forced&mask).bit_count() for d,mask in zip(seq,inc))
    def step(i,left,g):
        if min(left,default=0)<0:return
        if i==8:
            yield g
            return
        pool=[j for j in range(i+1,8) if left[j] and not g&idx[i,j]]
        for group in combinations(pool,left[i]):
            child=list(left)
            child[i]=0
            for j in group:child[j]-=1
            yield from step(i+1,child,g+sum(idx[i,j] for j in group))
    yield from step(0,deg,forced)

@lru_cache(None)
def color(g,k):
    if not g:return ()
    if not k or g.bit_count()>4*k:return None
    ds=[(g&m).bit_count() for m in inc]
    if max(ds)>k:return None
    v=ds.index(max(ds))
    first=(g&inc[v])&-(g&inc[v])
    def choices(rest,used):
        if not rest:
            yield used
            return
        i=(rest&-rest).bit_length()-1
        rest^=1<<i
        if ds[i]<k:yield from choices(rest,used)
        for j in range(i+1,8):
            if rest>>j&1 and g&idx[i,j]:
                yield from choices(rest^(1<<j),used|idx[i,j])
    a,b=edges[first.bit_length()-1]
    for match in choices(255^(1<<a)^(1<<b),first):
        tail=color(g^match,k-1)
        if tail is not None:return (match,)+tail

def check():
    counts=Counter()
    for seq in combinations_with_replacement(range(6),8):
        m,r=divmod(sum(seq),2)
        if r or m<16 or seq[0]<m-15:continue
        for g in maximal(seq,m):
            assert tuple((g&mask).bit_count() for mask in inc)==seq
            parts=color(g,5)
            assert parts and len(parts)<=5
            for p in parts:
                assert g&p==p and all((p&mask).bit_count()<=1 for mask in inc)
                g^=p
            assert g==0
            counts[m]+=1
    assert counts=={20:3507,19:1760,18:600,17:40,16:1}
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
