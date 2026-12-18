"""OpenAI Codex. Two-sided bit propagation for a central sign rectangle."""
from functools import lru_cache
from ordinary_bank import bank
from paired_corner import transpose

def restrict(families,other):
    # Each row in families has entries indexed by the opposite side.
    anybits=[]
    allbits=[]
    for values in other:
        a,b=values[0],values[0]
        for z in values[1:]:
            a|=z
            b&=z
        anybits.append(a)
        allbits.append(b)
    out=[]
    for i,values in enumerate(families):
        allow=sum((x>>i&1)<<j for j,x in enumerate(anybits))
        force=sum((x>>i&1)<<j for j,x in enumerate(allbits))
        out.append(tuple(z for z in values if z&allow==z and z&force==force))
    return tuple(out)

def propagate(L,R):
    if not all(L+R):return None
    while True:
        left=restrict(L,R)
        if not all(left):return None
        right=restrict(R,left)
        if not all(right):return None
        if left==L and right==R:return left,right
        L,R=left,right

@lru_cache(8192)
def domain(c,exc,Y,masks,m,q,v):
    rows=bank(c,exc,Y,masks,m,tuple(i for i in range(5)if q>>i&1))
    head=sum(s*d*(2*(m>>i&1)-1)for i,(s,d)in enumerate(exc))
    high=sum(1<<i for i,z in enumerate(masks)if z.bit_count()==3)
    # v is Zᵀd, and the ordinary degrees are one or three.
    return tuple(z for z in rows if head+2*z.bit_count()-len(masks)+
                 4*(z&high).bit_count()-2*high.bit_count()==v)

@lru_cache(4096)
def reduce(exc,c,X,pins,rows):
    Y=transpose(exc,c,X)
    ordered=sorted(rows,key=lambda r:r[1])
    masks=tuple(sum(z<<j for j,z in enumerate(b[1:])) for d,b,opts,h in ordered)
    R=tuple(domain(c,exc,Y,masks,m,q,v)for m,v,q in pins)
    L=tuple(tuple(z>>5 for z,a in opts)for d,b,opts,h in ordered)
    narrowed=propagate(L,R)
    if not narrowed:return None
    return tuple(sorted((d,b,tuple((z,a)for z,a in opts if z>>5 in keep),h)
                        for (d,b,opts,h),keep in zip(ordered,narrowed[0],strict=True)))
