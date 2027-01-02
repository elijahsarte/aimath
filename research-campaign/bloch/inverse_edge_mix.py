"""OpenAI Codex. Rule out weak minimizers using same-arc residual cancellation."""
from inverse_edge_weighted import (table,Q,pieces,s,GRID,THRESHOLD,prepare,price,
                                   interval_passes,lru_cache)

@lru_cache(None)
def chord(i,j,m,n):
    assert type(m) is type(n) is int and m>0 and n>0
    a,u,r=pieces(i)
    b,v,t=pieces(j)
    loss=s.penalty([s.isqrt((m*x+n*y)**2+(m*z+n*w)**2)+1+m*c+n*d
                    for (x,z,c),(y,w,d) in zip(r,t,strict=True)])
    return m*a+n*b-loss,m*u+n*v


def certify(p,l,i,t,off,ratios,depth=12):
    j=(i+1)%len(l)
    c,w,h=l[i]
    assert __debug__ and c>t and 0<w<1
    u,v=price(p,i,t)+off*h,price(p,j,t)+off*l[j][2]
    lines=[]
    for m,n in ratios:
        a,b=chord(i,j,m,n)
        lines.append((a-b*(t-THRESHOLD)+off*(m*h+n*l[j][2]),m,n))
    def upper(d):
        return t+(c-t)*(d**2/2-d**4/24+d**6/720)
    def clear(x):
        return any(a>=m*upper(x)+n*upper(w-x) for a,m,n in lines)
    def visit(x,y,d):
        if u>=upper(y) or v>=upper(w-x):
            return 1
        if any(a>=max(m*upper(x)+n*upper(w-x),m*upper(y)+n*upper(w-y))
               for a,m,n in lines):
            return 1
        z=(x+y)/2
        if not d or not clear(z):
            return 0
        b=visit(x,z,d-1)
        if not b:
            return 0
        g=visit(z,y,d-1)
        return b+g if g else 0
    return visit(Q(0),w,depth)
