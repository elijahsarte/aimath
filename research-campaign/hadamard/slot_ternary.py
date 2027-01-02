"""OpenAI Codex. Ternary affine support with shared undirected edge variables."""
from itertools import combinations

# Disjoint bitsets for coefficients +1 and -1 over F_3.
zero=(0,0)

def plus(x,y):
    a,b=x
    c,d=y
    return ((a&~(c|d))|(c&~(a|b))|(b&d),
            (b&~(c|d))|(d&~(a|b))|(a&c))

def pack(v):
    p=q=0
    for i,a in enumerate(v):
        if a%3==1:p|=1<<i
        if a%3==2:q|=1<<i
    return p,q

def shift(x,n):
    return x[0]<<n,x[1]<<n

def reduce_word(B,w):
    while w!=zero:
        i=max(w[0].bit_length(),w[1].bit_length())
        if i not in B:break
        w=plus(w,B[i][::-1] if w[0].bit_length()==i else B[i])
    return w

def extend(B,words):
    for w in words:
        a,b=reduce_word(B,w)
        if a|b:
            i=max(a.bit_length(),b.bit_length())
            B[i]=(a,b)if i==a.bit_length()else(b,a)

def negate(x):
    return x[::-1]

def support(groups,edges,*,plus=plus,extend=extend,negate=negate,reduce_word=reduce_word):
    if not all(groups):return None
    base={}
    extend(base,edges)
    total=zero
    references=[]
    diffs=[]
    for g in groups:
        r=next(iter(g.values()))
        total=plus(total,r)
        references.append(r)
        small={}
        extend(small,(plus(x,negate(r))for x in g.values()))
        diffs.append(tuple(small.values()))
    # At a leaf, basis already contains all groups but this site.
    def visit(lo,hi,B):
        if lo+1==hi:
            rhs=plus(total,negate(references[lo]))
            return [tuple(k for k,x in groups[lo].items()
                          if reduce_word(B,plus(rhs,x))==zero)]
        mid=(lo+hi)//2
        out=[]
        for a,b,c,d in ((lo,mid,mid,hi),(mid,hi,lo,mid)):
            C=B.copy()
            for ds in diffs[c:d]:extend(C,ds)
            out+=visit(a,b,C)
        return out
    keep=visit(0,len(groups),base)
    return tuple(keep)if all(keep)else None

def system(left,right,degree,walk,other_degree,other_walk,limL=None,limR=None,labels=None,*,
           pack=pack,plus=plus,negate=negate):
    n,m=len(left),len(right)
    offset=n*m
    groups=[]
    edges=[]
    for side,(rows,deg,(attrs,wants),bounds)in enumerate(
            ((left,degree,walk,limL),(right,other_degree,other_walk,limR))):
        width=1+len(attrs[0])
        U=[pack((1,)+u)for u in attrs]
        starts=[offset+width*i for i in range(len(rows))]
        for i,family in enumerate(rows):
            g={}
            for z in family:
                bits=sum((z>>k&1)<<(k*m+i) for k in range(n))if side else z<<(i*m)
                value=shift(pack((deg[i],)+wants[i][z]),starts[i])
                g[z]=plus(negate((bits,0))if side else(bits,0),value)
            groups.append(g)
        for i,j in combinations(range(len(rows)),2):
            if bounds is not None and (not any(bounds[i,x][1]>>j&1 for x in rows[i])
                                       or not any(bounds[j,x][1]>>i&1 for x in rows[j])):
                continue
            if labels is not None:labels.append((side,i,j))
            edges.append(plus(shift(U[i],starts[j]),shift(U[j],starts[i])))
        offset+=width*len(rows)
    return groups,edges

def prune(left,right,*args):
    result=support(*system(left,right,*args))
    return None if result is None else (result[:len(left)],result[len(left):])
