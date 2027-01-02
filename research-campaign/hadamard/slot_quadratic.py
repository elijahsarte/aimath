"""OpenAI Codex. Couple quadratic neighbor sums to linear opposite margins."""
from fractions import Fraction
from math import lcm
from slot_integer import compatible,dot,projections

def express(U,p):
    # Solve for one rational representation of p in the rows of U.
    rank=0
    pivots=[]
    rows=[list(map(Fraction,r))for r in zip(*U,p,strict=True)]
    for i in range(len(U)):
        at=next((k for k in range(rank,len(rows))if rows[k][i]),None)
        if at is None:continue
        rows[rank],rows[at]=rows[at],rows[rank]
        div=rows[rank][i]
        rows[rank]=[x/div for x in rows[rank]]
        for k,r in enumerate(rows):
            if k!=rank and r[i]:
                rows[k]=[x-r[i]*y for x,y in zip(r,rows[rank])]
        pivots.append(i)
        rank+=1
    if any(row[-1]for row in rows[rank:]):return None
    result=[Fraction(0)]*len(U)
    for i,row in zip(pivots,rows):result[i]=row[-1]
    scale=lcm(*(x.denominator for x in result))
    coeff=tuple(int(scale*x)for x in result)
    assert all(scale*x==dot(coeff,col)for x,col in zip(p,zip(*U)))
    return scale,coeff

def signs(head,width):
    return tuple(tuple(2*(x>>i&1)-1 for x in head)for i in range(width))

def equations(L,R,headL,headR,degL,degR,walkL,walkR,width=5,diagonal=24):
    attrs,wants=walkL
    other,demand=walkR
    U=list(zip(*((1,)+a for a in attrs),strict=True))
    B=list(zip(*((1,)+a for a in other),strict=True))
    Y=signs(headL,width)
    X=signs(headR,width)
    P=projections(U,R)
    values={}
    for j,p in enumerate(P):
        if p is None:continue
        u=U[j]
        head=tuple(dot(u,y)for y in Y)
        vals=[]
        for k,row in enumerate(L):
            base=diagonal*u[k]-sum(u)-sum(c*y[k]for c,y in zip(head,Y))
            vals.append({z:base+4*(degL[k]if j==0 else wants[k][z][j-1])for z in row})
        values[j]=vals
    done=set()
    for i,p in enumerate(P):
        if p is None:continue
        code=express(B,p)
        if code is None:continue
        scale,coeff=code
        neighbor=[{z:dot(coeff,(degR[k],)+demand[k][z])for z in row}for k,row in enumerate(R)]
        for j in values:
            if (j,i)in done:continue
            done.add((i,j))
            q=P[j]
            target=scale*(diagonal*dot(p,q)-sum(p)*sum(q)-sum(dot(p,x)*dot(q,x)for x in X))
            left=[{z:scale*values[i][k][z]*values[j][k][z]for z in row}for k,row in enumerate(L)]
            right=[{z:-4*q[k]*neighbor[k][z]for z in row}for k,row in enumerate(R)]
            yield left+right,target

def narrow(L,R,headL,headR,degL,degR,walkL,walkR):
    keep=L+R
    for maps,target in equations(L,R,headL,headR,degL,degR,walkL,walkR):
        terms=[{a[z]for z in row}for a,row in zip(maps,keep)]
        support=compatible(terms,target)
        if support is None:return None
        keep=tuple(tuple(z for z in row if a[z]in ok)
                   for row,a,ok in zip(keep,maps,support,strict=True))
    return keep[:len(L)],keep[len(L):]
