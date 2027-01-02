"""OpenAI Codex. Pair supports across a central sign rectangle."""
from functools import lru_cache
from slot_arc import domain,transpose,propagate

def revise(L,R,heads,degree,threshold,targets=None,limits=None):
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
                    if limits is not None:
                        from_k=limits.get((k,y),(0,-1))
                        if left==0 and from_k[0]>>i&1:continue
                        if left==1 and not (from_k[1]>>i&1):continue
                    if left==0:
                        miss=True
                    elif left==1 and degree[i] and degree[k]:
                        hit=True
                    else:continue
                    nextset.add(x)
                    if hit and miss:break
                minimum[x]|=(not miss)<<k
                maximum[x]|=hit<<k
            alive=nextset
            if not alive:return None
        alive={x for x in alive if minimum[x].bit_count()<=degree[i]<=maximum[x].bit_count()}
        if targets is not None:
            from slot_arc_walk import sums
            attrs,wants=targets
            alive={x for x in alive if x in wants[i] and
                   wants[i][x] in sums(attrs,degree[i],minimum[x],maximum[x])}
        if limits is not None:
            from slot_reciprocal import consensus
            assert targets is not None
            for x in alive:
                old=limits.get((i,x),(0,-1))
                z=consensus(attrs,degree[i],minimum[x],maximum[x],wants[i][x])
                assert z is not None
                assert old[0]&z[0]==old[0] and old[1]&z[1]==z[1]
                limits[i,x]=z
        if not alive:return None
        keep.append(tuple(x for x in family if x in alive))
    return tuple(keep)

def close(L,R,headL,headR,degL,degR,threshold,walkL=None,walkR=None,reciprocal=False):
    limL={} if reciprocal else None
    limR={} if reciprocal else None
    while True:
        old=(limL.copy(),limR.copy()) if reciprocal else (None,None)
        z=propagate(L,R)
        if z is None:return None
        left,right=z
        left=revise(left,right,headL,degL,threshold,walkL,limL)
        if left is None:return None
        right=revise(right,left,headR,degR,threshold,walkR,limR)
        if right is None:return None
        if reciprocal>=2:
            from slot_arc_parity import prune
            narrow=prune(left,right,degL,walkL,degR,walkR)
            if narrow is None:return None
            left,right=narrow
        if reciprocal>=3:
            from slot_ternary import prune
            narrow=prune(left,right,degL,walkL,degR,walkR,limL,limR)
            if narrow is None:return None
            left,right=narrow
        if reciprocal>=4:
            from slot_integer import narrow as integer
            narrow=integer(left,right,headL,headR,degL,degR,walkL,walkR)
            if narrow is None:return None
            left,right=narrow
        if reciprocal>=5:
            from slot_quadratic import narrow as quadratic
            narrow=quadratic(left,right,headL,headR,degL,degR,walkL,walkR)
            if narrow is None:return None
            left,right=narrow
            narrow=quadratic(right,left,headR,headL,degR,degL,walkR,walkL)
            if narrow is None:return None
            right,left=narrow
        if reciprocal>=6:
            from slot_gram import narrow as gram
            narrow=gram(left,right,headL,headR,degL,degR,walkL,walkR,limL,limR)
            if narrow is None:return None
            left,right=narrow
        if reciprocal>=7:
            from slot_mod4 import narrow as mod4
            narrow=mod4(left,right,headL,headR,degL,degR,walkL,walkR,limL,limR,threshold)
            if narrow is None:return None
            left,right=narrow
        if left==L and right==R and old==(limL,limR):return left,right
        L,R=left,right

@lru_cache(2048)
def reduce_pair(exc,c,X,pins,rows,walk=None,reciprocal=False):
    Y=transpose(exc,c,X)
    ordered=sorted(rows,key=lambda r:r[1])
    masks=tuple(sum(z<<j for j,z in enumerate(b[1:])) for d,b,opts,h,*_ in ordered)
    R=tuple(domain(c,exc,Y,masks,m,q,v)for m,v,q in pins)
    L=tuple(tuple(z>>5 for z,a in opts)for d,b,opts,h,*_ in ordered)
    headL=tuple(opts[0][0]&31 for d,b,opts,h,*_ in ordered)
    headR=tuple(sum(1<<j for j,(s,d)in enumerate(exc)if (s>0)==(m>>j&1))
                for m,v,q in pins)
    degL=tuple(r[0]for r in ordered)
    degR=tuple(2*m.bit_count()-3-q.bit_count()for m,v,q in pins)
    walkL=walkR=None
    if walk is not None:
        from slot_arc_walk import transpose_demands
        attrs=tuple(r[1]for r in ordered)
        wants=tuple({z>>5:a for z,a in r[2]}for r in ordered)
        walkL=attrs,wants
        walkR=transpose_demands(exc,X,*walk,pins,ordered,R)
    narrowed=close(L,R,headL,headR,degL,degR,7,walkL,walkR,reciprocal)
    if not narrowed:return None
    return tuple(sorted((d,b,tuple((z,a)for z,a in opts if z>>5 in keep),h)
                        for (d,b,opts,h,*_),keep in zip(ordered,narrowed[0],strict=True)))
