"""OpenAI Codex. Exact projected Gram targets for ordinary adjacency moments."""
from itertools import product

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def projections(U,domains):
    # Each opposite option is a signed ordinary column, mask 1 = +1.
    images=[]
    for v in U:
        total=sum(v)
        image=[]
        for family in domains:
            seen={2*sum(a for j,a in enumerate(v) if z>>j&1)-total for z in family}
            if len(seen)!=1:break
            image.append(next(iter(seen)))
        else:
            images.append(tuple(image))
            continue
        images.append(None)
    return images

def kernel(attrs,heads,opposite,width=5,diagonal=24):
    # G is the ordinary adjacency matrix, [head | tail] its signed row block.
    U=list(zip(*((1,)+row for row in attrs),strict=True))
    signs=[tuple(2*(z>>j&1)-1 for z in heads)for j in range(width)]
    tail=projections(U,opposite)
    images={i:tuple(dot(u,c)for c in signs)+v
            for i,(u,v) in enumerate(zip(U,tail))if v is not None}
    result={}
    for i,j in product(images,repeat=2):
        k=dot(images[i],images[j])-diagonal*dot(U[i],U[j])+sum(U[i])*sum(U[j])
        if k%4 or (i==j and k%8):return None
        result[i,j]=k//4
    return result

def compatible(values,target):
    # Exact support in a scalar integer sum, retaining gaps.
    possible=[{0}]
    for family in values:
        possible.append({s+x for s in possible[-1] for x in family})
    if target not in possible[-1]:return None
    remain={target}
    result=[]
    for before,family in reversed(list(zip(possible[:-1],values))):
        keep=set()
        new=set()
        for x in family:
            for t in remain:
                if t-x in before:
                    keep.add(x)
                    new.add(t-x)
        result.append(keep)
        remain=new
    return tuple(reversed(result))

def prune(rows,degree,walk,targets):
    if targets is None:return None
    attrs,wants=walk
    keep=rows
    for (i,j),target in targets.items():
        vals=tuple({x:(1 if i==0 else attrs[k][i-1])*
                     (degree[k] if j==0 else wants[k][x][j-1])for x in row}
                   for k,row in enumerate(keep))
        feasible=compatible(tuple(set(d.values())for d in vals),target)
        if feasible is None:return None
        keep=tuple(tuple(x for x,v in d.items()if v in allowed)
                   for d,allowed in zip(vals,feasible))
    return keep

def narrow(left,right,headL,headR,degL,degR,walkL,walkR):
    # Called only after ternary support. Head masks are the five actual positive signs.
    K=kernel(walkL[0],headL,right)
    H=kernel(walkR[0],headR,left)
    L=prune(left,degL,walkL,K)
    if L is None:return None
    R=prune(right,degR,walkR,H)
    if R is None:return None
    return L,R
