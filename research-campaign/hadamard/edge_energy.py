"""Subcubic row sums refined by a lower bound on graph-edge energy."""
from degree_three import profiles, weighted, n
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from functools import lru_cache
@lru_cache(None)
def vectors(t,h,s,par):
    allowed=[u for u in range(-5,7) if u%2==par and 2*u*u-u<=h]
    return [v for v in combinations_with_replacement(allowed,t) if sum(v)==s and 2*sum(u*u for u in v)==h+s]
def expand():
    for p in profiles():
        for (m,h,U,P),row in weighted(p):
            assert h==m
            for r in product(*(vectors(t,c,s,(i+m)%2) for i,(t,(c,s)) in enumerate(zip(p,row)))):
                yield p, m, [(d,z) for d,lst in enumerate(r) for z in lst]
def loss(m,rows):
    d,u=zip(*rows)
    r=[4*z-1 for z in u]
    a=[Q(1,24-4*i) for i in d]
    x,y,z=[sum(w*i**j for w,i in zip(a,d)) for j in range(3)]
    f,k=[sum(w*i**j*b for w,i,b in zip(a,d,r)) for j in range(2)]
    z+=Q(m,4)
    s=(f*z-y*k)/((1-x)*z+y*y)
    t=(k+y*s)/z
    q=[w*(b+s-i*t) for w,i,b in zip(a,d,r)]
    assert sum(q)==s and 4*sum(v*i for v,i in zip(q,d))==t*m
    stubs=sorted(v for v,i in zip(q,d) for _ in range(i))
    var=4*sum((stubs[i]+stubs[-i-1]-t/4)**2 for i in range(m))
    surplus=sum(v*b for v,b in zip(q,r))-n
    simple=2*sum(sum(sorted((v+w-t/4)**2 for j,w in enumerate(q) if i!=j and d[j])[:d[i]]) for i,v in enumerate(q))
    return surplus,max(var,simple),q,t/4
@lru_cache(None)
def multisets(k,U,V,lo=-5):
    if U*U>k*V:return []
    if k==0:return [()] if U==V==0 else []
    return [(j,)+w for j in range(lo,7) for w in multisets(k-1,U-j,V-j*j,j)]
def dual(m,rows):
    d,u=zip(*rows)
    U=sum(u)
    V=(m+U)//2
    vs=multisets(n,U,V)
    assert len(vs)==1
    v=vs[0]
    if max(abs(i+j-(4*j-1)) for i,j in rows)>sum(abs(j-1) for j in v):return False
    assert tuple(sorted(u))==v
    assert set(v) <= ({0,1} if U>=0 else {-1,0})
    edge8=sum((i+j)**2 for i,j in rows)-24*V+U*U
    if edge8<0:return False
    P=sum(i*j for i,j in rows)
    if U<0 and edge8>-4*P:return False
    return True
def hist(k,d,cross):
    for v in combinations_with_replacement(range(d+1),k):
        if sum(v)==cross:yield v
def residual(p,m,rows):
    s,v,q,t=loss(m,rows)
    if s*3<v or not dual(m,rows): return
    a,b=sorted(set(i for i,j in rows if i))
    f,g=(next(z for (d,u),z in zip(rows,q) if d==i) for i in (a,b))
    for c in range(a*p[a]%2,min(a*p[a],b*p[b])+1,2):
        e1,e2=(a*p[a]-c)//2,(b*p[b]-c)//2
        energy=4*(e1*(2*f-t)**2+e2*(2*g-t)**2+c*(f+g-t)**2)
        if energy<s or energy>3*s:continue
        for ix,iy in product(hist(p[a],a,c),hist(p[b],b,c)):
            x=[4*(a*(2*f-t)+j*(g-f)) for j in ix]+[4*(b*(2*g-t)+j*(f-g)) for j in iy]
            norm=sum(z*z for z in x)
            if 12*(energy-s)<=norm<=36*(energy-s):
                yield c,ix,iy,x,energy-s
def check():
    from collections import Counter
    stages=Counter()
    survivors={}
    for p,m,rows in expand():
        stages['expanded']+=1
        s,v,_,_=loss(m,rows)
        if s*3<v: continue
        stages['variance']+=1
        if not dual(m,rows):continue
        stages['dual']+=1
        assert len(dict(rows))==len(set(rows))
        cs={c for c,*_ in residual(p,m,rows)}
        if cs:
            assert m not in survivors
            survivors[m]=(p,dict(rows),cs)
    assert stages=={'expanded':39,'variance':11,'dual':4}
    assert survivors=={
        19:((6,0,13,4),{0:1,2:1,3:0},{10,12}),
        22:((1,11,0,11),{0:0,1:1,3:1},{3,5,7,9,11}),
        27:((3,0,6,14),{0:-1,2:-1,3:0},{8,10,12})}
    print(stages,survivors)
if __name__=="__main__":check()
