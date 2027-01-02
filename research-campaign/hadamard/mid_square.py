"""OpenAI Codex. Characterize three price-screen survivors."""
from shape_four import solve
from math import gcd,isqrt
r=(-1,7,7,3,3,-1,-1)+(3,)*16
base=((0,3),(0,4),(5,6),(5,7),(5,8),(5,9),(6,10),(6,11),(6,12))
graphs=[
[(7, 13), (7, 14), (8, 10), (8, 15), (10, 16), (9, 11), (9, 17), (11, 18), (15, 19), (15, 20), (16, 13), (16, 21), (13, 22), (12, 22), (12, 19), (22, 17), (19, 14), (17, 20), (14, 18), (20, 21), (18, 21)],
[(7, 10), (7, 13), (10, 14), (13, 15), (13, 16), (14, 17), (14, 18), (8, 17), (8, 19), (17, 20), (9, 11), (9, 21), (11, 22), (18, 22), (18, 15), (22, 19), (15, 21), (19, 16), (21, 20), (16, 12), (20, 12)],
[(7, 10), (7, 13), (10, 14), (13, 15), (13, 16), (14, 17), (14, 18), (8, 11), (8, 19), (11, 20), (9, 17), (9, 21), (17, 22), (12, 22), (12, 15), (22, 19), (15, 21), (19, 16), (21, 20), (16, 18), (20, 18)]]

def gram(g):
    R=[[24*(i==j)-1 for j in range(23)]for i in range(23)]
    for a,b in base+tuple(g):
        assert R[a][b]==-1
        R[a][b]=R[b][a]=3
    return R

if __name__=='__main__':
    for g in graphs:
        R=gram(g)
        x,D=solve(R,r)
        assert sum(v*t for v,t in zip(x,r))==23*D and isqrt(D)**2==D
        k=gcd(*x,D)
        print(isqrt(D),D//k,[v//k for v in x])

def columns(R,r):
    x,D=solve(R,r)
    k=gcd(D,*x)
    n=len(x)
    X=[v//k for v in x]
    M=[solve(R,[int(j==i) for i in range(n)])[0] for j in range(n)]
    assert all(sum(row[i]*R[i][j] for i in range(n))==D*(a==j)for a,row in enumerate(M)for j in range(n))
    def half(a,b):
        partial=[(0,(),0)]
        for i in range(a,b):
            partial=[(v+t*X[i],s+(t,),d+M[i][i]+2*t*sum(M[i][a+j]*w for j,w in enumerate(s)))for v,s,d in partial for t in (-1,1)]
        return partial
    h=half(0,11)
    tails={}
    for v,s,d in half(11,n):
        tails.setdefault(v,[]).append((s,d))
    for v,s,d in h:
        if D//k-v not in tails:continue
        u=[sum(M[j][i]*t for i,t in enumerate(s))for j in range(11,n)]
        for z,c in tails[D//k-v]:
            if d+c+2*sum(t*w for t,w in zip(z,u))==D:
                yield s+z

if __name__=='__main__':
    from collections import Counter
    for g in graphs:
        R=gram(g)
        cs=list(columns(R,r))
        print(len(cs),Counter(sum(c) for c in cs))

def cliques(R,r):
    cs=list(columns(R,r))
    labels=[solve(R,c)[0] for c in cs]
    adj=[{j for j,d in enumerate(cs)if j>i and sum(t*w for t,w in zip(row,d))==0}for i,row in enumerate(labels)]
    def visit(taken,left):
        if len(taken)==23:
            yield tuple(cs[i]for i in taken)
            return
        for i in sorted(left):
            if len(taken)+len(left)<23:return
            left.remove(i)
            yield from visit(taken+(i,),left&adj[i])
    yield from visit((),set(range(len(cs))))

def reject(R,labels):
    assert tuple(labels)==r
    i=[gram(g) for g in graphs].index(R)
    assert len(list(columns(R,r)))==55
    assert next(cliques(R,r),None) is None
    return i

if __name__=='__main__':
    assert [reject(gram(g),r) for g in graphs]==[0,1,2]
    print('PASS three square cases')
