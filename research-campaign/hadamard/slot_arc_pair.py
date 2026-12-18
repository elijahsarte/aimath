"""OpenAI Codex. Pair supports across a central sign rectangle."""
from functools import lru_cache
from slot_arc import domain,transpose,propagate

def revise(L,R,heads,degree,threshold):
    # A positive intersection must be threshold or threshold+1.
    keep=[]
    N=len(R)
    full=(1<<N)-1
    for i,family in enumerate(L):
        alive=set(family)
        minimum=dict.fromkeys(family,0)
        maximum=dict.fromkeys(family,0)
        for k,other in enumerate(L):
            if i==k:continue
            avail=[0]*4
            for j,zs in enumerate(R):
                for z in zs:
                    avail[2*(z>>i&1)+(z>>k&1)]|=1<<j
            shared=(heads[i]&heads[k]).bit_count()
            nextset=set()
            for x in alive:
                hit=miss=False
                inv=full^x
                zero=(avail[0]&inv)|(avail[2]&x)
                one=(avail[1]&inv)|(avail[3]&x)
                if zero|one!=full:continue
                for y in other:
                    if y&~one or (full^y)&~zero:continue
                    left=shared+(x&y).bit_count()-threshold
                    if left==0:
                        miss=True
                    elif left==1 and degree[i] and degree[k]:
                        hit=True
                    else:continue
                    nextset.add(x)
                    if hit and miss:break
                minimum[x]+=not miss
                maximum[x]+=hit
            alive=nextset
            if not alive:return None
        alive={x for x in alive if minimum[x]<=degree[i]<=maximum[x]}
        if not alive:return None
        keep.append(tuple(x for x in family if x in alive))
    return tuple(keep)

def close(L,R,headL,headR,degL,degR,threshold):
    while True:
        z=propagate(L,R)
        if z is None:return None
        left,right=z
        left=revise(left,right,headL,degL,threshold)
        if left is None:return None
        right=revise(right,left,headR,degR,threshold)
        if right is None:return None
        if left==L and right==R:return left,right
        L,R=left,right

@lru_cache(2048)
def reduce_pair(exc,c,X,pins,rows):
    Y=transpose(exc,c,X)
    ordered=sorted(rows,key=lambda r:r[1])
    masks=tuple(sum(z<<j for j,z in enumerate(b[1:])) for d,b,opts,h in ordered)
    R=tuple(domain(c,exc,Y,masks,m,q,v)for m,v,q in pins)
    L=tuple(tuple(z>>5 for z,a in opts)for d,b,opts,h in ordered)
    headL=tuple(opts[0][0]&31 for d,b,opts,h in ordered)
    headR=tuple(sum(1<<j for j,(s,d)in enumerate(exc)if (s>0)==(m>>j&1))
                for m,v,q in pins)
    degL=tuple(r[0]for r in ordered)
    degR=tuple(2*m.bit_count()-3-q.bit_count()for m,v,q in pins)
    narrowed=close(L,R,headL,headR,degL,degR,7)
    if not narrowed:return None
    return tuple(sorted((d,b,tuple((z,a)for z,a in opts if z>>5 in keep),h)
                        for (d,b,opts,h),keep in zip(ordered,narrowed[0],strict=True)))
