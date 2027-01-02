"""OpenAI Codex. Tilt joint residual bounds before projecting onto the second arc."""
from functools import lru_cache
from inverse_edge_pair import (Q,s,prepare,interval_passes,combinations_with_replacement,
                               OFFSET,pieces,THRESHOLD,price,GRID)


@lru_cache(None)
def combined(j,k,m,n):
    assert type(m) is type(n) is int and m>0 and n>0
    a,lam,r=pieces(j)
    b,mu,t=pieces(k)
    err=s.penalty([s.isqrt((m*x+n*u)**2+(m*y-n*v)**2)+1+m*l+n*h
                   for (x,y,l),(u,v,h) in zip(r,t,strict=True)])
    return m*a+n*b-err,m*lam+n*mu


def table(p,l,t,off,ratios=((1,1),(1,2),(2,1)),depth=12,*,diagonal=None):
    assert __debug__ and all(c>t and 0<w<1 for c,w,_ in l)
    size=len(p)
    base=[price(p,j,t)+off*l[j][2] for j in range(size)]
    weak=[j for j in range(size) if not interval_passes(p,l,j,t,off)]
    @lru_cache(None)
    def lines(j,k):
        out=[]
        for m,n in ratios:
            a,b=combined(j,k,m,n) if j<=k else combined(k,j,n,m)
            value=a-b*(t-THRESHOLD)+off*(m*l[j][2]+n*l[k][2])
            out.append((value/n,Q(m,n)))
        if diagonal is not None and j==k and j in diagonal:
            out.append((2*(diagonal[j]+off*l[j][2]),Q(1)))
        return out
    def test(i,j):
        c,w,_=l[i]
        def upper(d):
            return t+(c-t)*(d*d/2-d**4/24+d**6/720)
        a=(i+1)%size
        b=(j+1)%size
        prices=[(base[k],lines(i,k),lines(a,k)) for k in (j,b)]
        def cover(x,y,m):
            u,v=upper(y),upper(w-x)
            if u<=base[i] or v<=base[a]:
                return 1
            rows=[]
            for h,r,s in prices:
                floor=max(h,max(A-B*u for A,B in r),max(A-B*v for A,B in s))
                rows.append((None,[(floor,Q(0))]))
            if interval_passes(rows,(l[j],l[b]),0,t,Q(0)):
                return 1
            if not m:
                return 0
            z=(x+y)/2
            r=cover(x,z,m-1)
            if not r:
                return 0
            s=cover(z,y,m-1)
            return r+s if s else 0
        return cover(Q(0),w,depth)
    return {(GRID[i],GRID[j]):test(i,j) for i,j in combinations_with_replacement(weak,2)}


def check():
    p,l=prepare()
    t=Q('.45209')
    off=Q('.0160886301')
    a=table(p,l,t,off)
    assert len(a)==10 and sum(a.values())==38
    assert {k for k,v in a.items() if not v}=={(269,269),(490,490)}
    print('unresolved at',t,off,[k for k,v in a.items() if not v])


if __name__=='__main__':
    check()
