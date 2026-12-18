"""OpenAI Codex. Affine module support over Z/4 with positive intersections."""
from itertools import combinations
from slot_ternary import shift,system,support

def pack(vals):
    lo=hi=0
    for i,x in enumerate(vals):
        lo|=(x&1)<<i
        hi|=(x>>1&1)<<i
    return lo,hi

def negate(x):
    return x[0],x[1]^x[0]

def plus(x,y):
    return x[0]^y[0],x[1]^y[1]^(x[0]&y[0])

def twice(x):
    return 0,x[0]

def reduce_word(B,w):
    while w[0]|w[1]:
        i=max(w[0].bit_length(),w[1].bit_length())
        if i not in B:break
        b=B[i]
        lo=w[0].bit_length()==i
        if b[0].bit_length()==i:
            if not lo:w=plus(w,twice(b))
            elif w[1].bit_length()==i:w=plus(w,b)
            else:w=plus(w,negate(b))
        elif lo:break
        else:w=plus(w,b)
    return w

def extend(B,words):
    for w in words:
        while True:
            x=reduce_word(B,w)
            i=max(x[0].bit_length(),x[1].bit_length())
            if not i:break
            if x[0].bit_length()==i:
                prev=B.get(i)
                B[i]=x if x[1].bit_length()<i else negate(x)
                if prev is None:break
                assert prev[0].bit_length()<i
                w=plus(prev,twice(x))
            else:
                assert i not in B
                B[i]=x
                w=twice(x)

def products(z,n):
    bits=0
    for i in reversed(range(n-1)):
        bits<<=n-i-1
        if z>>i&1:bits|=z>>(i+1)
    return bits,0

def build(L,R,headL,headR,degL,degR,walkL,walkR,limL=None,limR=None,threshold=7):
    labels=[]
    groups,edges=system(L,R,degL,walkL,degR,walkR,limL,limR,labels,
                        pack=pack,plus=plus,negate=negate)
    offset=len(L)*len(R)+sum(len(attrs)*(1+len(attrs[0]))for attrs,_ in (walkL,walkR))
    nodes={}
    for side,heads,inputs in ((0,headL,groups[len(L):]),(1,headR,groups[:len(L)])):
        n=len(heads)
        pairs=list(combinations(range(n),2))
        fixed=shift(pack((heads[i]&heads[j]).bit_count()-threshold for i,j in pairs),offset)
        for k,(i,j)in enumerate(pairs):
            nodes[side,i,j]=1<<(offset+k)
        for k,g in enumerate(inputs):
            for z in g:
                word=plus(g[z],shift(products(z,n),offset))
                g[z]=word if k else plus(word,fixed)
        offset+=len(pairs)
    assert len(edges)==len(labels)
    return groups,[plus(w,(nodes[edge],0))for edge,w in zip(labels,edges)]

def feasible(groups,edges):
    return support(groups,edges,plus=plus,extend=extend,negate=negate,reduce_word=reduce_word)

def narrow(L,R,*args):
    z=feasible(*build(L,R,*args))
    return None if z is None else (z[:len(L)],z[len(L):])
