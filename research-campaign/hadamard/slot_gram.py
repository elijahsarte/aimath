"""OpenAI Codex. Both raw Gram equations on a common ternary system."""
from itertools import combinations
from slot_ternary import system,pack,shift,plus,support

def products(z,n):
    # Column of upper triangular products of a signed vector.
    pos=neg=0
    for i in reversed(range(n-1)):
        x=z>>(i+1)
        inv=x^((1<<(n-i-1))-1)
        if not (z>>i&1):x,inv=inv,x
        pos=(pos<<(n-i-1))|x
        neg=(neg<<(n-i-1))|inv
    return pos,neg

def build(L,R,headL,headR,degL,degR,walkL,walkR,limL=None,limR=None,width=5):
    labels=[]
    groups,edges=system(L,R,degL,walkL,degR,walkR,limL,limR,labels)
    offset=len(L)*len(R)+sum(len(attrs)*(1+len(attrs[0]))for attrs,_ in (walkL,walkR))
    nodes={}
    for side,heads,inputs in ((0,headL,groups[len(L):]),(1,headR,groups[:len(L)])):
        n=len(heads)
        pairs=list(combinations(range(n),2))
        fixed=shift(pack(1+width-2*(heads[i]^heads[j]).bit_count()for i,j in pairs),offset)
        for k,(i,j)in enumerate(pairs):
            nodes[side,i,j]=1<<(offset+k)
        for k,g in enumerate(inputs):
            for z in g:
                word=plus(g[z],shift(products(z,n),offset))
                g[z]=word if k else plus(word,fixed)
        offset+=len(pairs)
    assert len(edges)==len(labels)
    # 4 is one modulo three.
    return groups,[plus(w,(nodes[edge],0))for edge,w in zip(labels,edges)]

def narrow(L,R,*args):
    z=support(*build(L,R,*args))
    return None if z is None else (z[:len(L)],z[len(L):])
