"""Exact checks of the cross-valence recurrence and nonconstant pairs."""
from functools import lru_cache
from reciprocal import goodman

@lru_cache(None)
def D(p,k,j):
    if k<0 or k>=p:
        return 0
    if j==0:
        return int(k==0)
    if j==-1:
        return -int(k==1)
    return goodman(p,k,j)

def difference(P=40,J=80):
    count=0
    for p in range(2,P+1):
        for k in range(p):
            for j in range(1,J+1):
                left=D(p,k,j)-2*D(p,k,j-1)+D(p,k,j-2)
                right=sum(a*D(p-1,k-i,j) for i,a in enumerate((1,2,1)))
                assert left==right
                count+=1
    return count

def chain(pairs,J=50):
    # Inverse lift, starting with constant series one.
    n=J+len(pairs)
    basis=[[1]+[0]*n]
    count=0
    for p,(u,v) in enumerate(pairs,1):
        sig=u+v
        prod=u*v
        def lift(g):
            f=[0,g[0]]
            for m in range(2,n+1):
                f.append(g[m-1]+sig*f[-1]-prod*f[-2])
            return f
        basis=[[1]+[0]*n]+[lift(g) for g in basis]
        for l in range(1,p+1):
            f=[0]*(n+1)
            for k in range(1,p+1):
                c=int(k==l)-f[k]
                f=[a+c*b for a,b in zip(f,basis[k])]
            for j in range(1,J+1):
                assert abs(f[p+j])<=D(p,p-l,j)
                count+=1
    return count

if __name__=='__main__':
    print(difference(),'cross-valence second differences')
    print(chain([(1,1),(0,-1),(1,-1),(0,0),(-1,-1)]*4),
          'independent basis checks with varying products')
