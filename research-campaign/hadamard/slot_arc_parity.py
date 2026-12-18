"""OpenAI Codex. One linear system over F₂ for both central orientations."""
from itertools import combinations_with_replacement

def alternating(attributes,neighbor_sum):
    # Pack the independent entries of symmetrization, retaining diagonal.
    val=0
    for i,j in combinations_with_replacement(range(len(attributes)),2):
        x=attributes[i]*neighbor_sum[j]
        if i!=j:x+=attributes[j]*neighbor_sum[i]
        val=2*val+(x&1)
    return val

def families(left,right,degree,walk,other_degree,other_walk):
    n,m=len(left),len(right)
    shift=n*m
    out=[]
    for side,(opts,d,(attrs,wants)) in enumerate(((left,degree,walk),(right,other_degree,other_walk))):
        for i,row in enumerate(opts):
            code={}
            for z in row:
                bits=sum((z>>k&1)<<(k*m+i) for k in range(n)) if side else z<<(i*m)
                delta=alternating((1,)+attrs[i],(d[i],)+wants[i][z])
                code[z]=bits|(delta<<shift)
            out.append(code)
        shift+=((len(attrs[0])+1)*(len(attrs[0])+2)//2)
    return out

def remainder(table,x):
    while x:
        p=x.bit_length()
        if p not in table:break
        x^=table[p]
    return x

def filter_codes(groups):
    if not all(groups):return None
    refs=[next(iter(d.values()))for d in groups]
    total=0
    for x in refs:total^=x
    diffs=[tuple(x^a for x in d.values()if x!=a)for d,a in zip(groups,refs)]
    result=[]
    for i,G in enumerate(groups):
        pivots={}
        for j,row in enumerate(diffs):
            if j==i:continue
            for x in row:
                r=remainder(pivots,x)
                if r:pivots[r.bit_length()]=r
        keep=tuple(z for z,x in G.items()if not remainder(pivots,total^refs[i]^x))
        if not keep:return None
        result.append(keep)
    return tuple(result)

def prune(left,right,degree,walk,other_degree,other_walk):
    z=filter_codes(families(left,right,degree,walk,other_degree,other_walk))
    return None if z is None else (z[:len(left)],z[len(left):])
