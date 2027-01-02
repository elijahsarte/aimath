"""OpenAI Codex. Compare exact harmonic block prices with Cartesian PDE solves."""
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache


def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def closed(x,y,b,r,coeff):
    assert x>0 and x*y-b*b==1
    t=(x+y)/2
    c=(-((x-y)/4),-b/2)
    pos,neg=(t+1)/2,(t-1)/2
    power=(Q(1),Q(0))
    def det(k):
        return pos**(k+1)-neg**(k+1)
    value=Q(0)
    for k,g in enumerate(coeff):
        num=det(k)*(g[0]**2+g[1]**2)+mul(power,mul(g,g))[0]
        assert num>=0 and det(k+1)>0
        value+=r**(2*k+4)*num/(16*(k+1)**2*(k+2)*det(k+1))
        power=mul(power,c)
    return value


@lru_cache(None)
def integral(p,q,r):
    if p%2 or q%2:return Q(0)
    a,c=p//2,q//2
    s=a+c
    return (Q(factorial(p)*factorial(q),
              4**s*factorial(a)*factorial(c)*factorial(s))*
            r**(2*s+4)/(2*(s+1)*(s+2)))


def cartesian(x,y,b,r,coeff):
    basis=[(n-k,k) for n in range(len(coeff)) for k in range(n+1)]
    idx={monomial:i for i,monomial in enumerate(basis)}
    dim=len(basis)
    mat=[[Q(0)]*(dim+1) for _ in basis]
    for j,(p,q) in enumerate(basis):
        for a,c,factor in ((p,q,r*r),(p+2,q,-1),(p,q+2,-1)):
            if a>=2:mat[idx[a-2,c]][j]-=factor*x*a*(a-1)
            if c>=2:mat[idx[a,c-2]][j]-=factor*y*c*(c-1)
            if a*c:mat[idx[a-1,c-1]][j]-=factor*2*b*a*c
    for (p,q),row in zip(basis,mat):
        a,c=coeff[p+q]
        row[-1]=comb(p+q,q)*(a,-c,-a,c)[q%4]
    force=[row[-1] for row in mat]
    for i in range(dim):
        j=next(j for j in range(i,dim) if mat[j][i])
        mat[i],mat[j]=mat[j],mat[i]
        mat[i]=[v/mat[i][i] for v in mat[i]]
        for j in range(dim):
            if i!=j and mat[j][i]:
                mat[j]=[a-mat[j][i]*d for a,d in zip(mat[j],mat[i])]
    return sum(f*row[-1]*integral(p+a,q+c,r)
               for (p,q),f in zip(basis,force) if f
               for (a,c),row in zip(basis,mat) if row[-1])


def check():
    count=0
    for x,b in [(Q(1),Q(0)),(Q(2),Q(3,5)),(Q(3,4),Q(-1,3))]:
        y=(1+b*b)/x
        for k in range(9):
            r=Q(k+2,k+4)
            for a,c in [(1,0),(0,1),(3,-5)]:
                coeff=[(Q(0),Q(0))]*k+[(Q(a),Q(c))]
                assert cartesian(x,y,b,r,coeff)==closed(x,y,b,r,coeff)
                count+=1
            coeff=[(Q(i+1,3),Q(2-i,5)) for i in range(k+1)]
            assert cartesian(x,y,b,r,coeff)==closed(x,y,b,r,coeff)
            count+=1
    print(count)


if __name__=='__main__':
    assert __debug__
    check()
