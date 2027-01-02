"""OpenAI Codex. Analytic weights in the Parseval derivative bound."""
from math import comb
from inverse_kernel import Q,upper_sqrt,R


def estimate(n,rho,a,m):
    assert __debug__ and n in (2,3,4) and m in (2,3) and 0<a<1 and R<rho<1
    x=R/rho
    norm=sum(comb(m-1,j)**2*a**(2*j) for j in range(m))/(1-a*a)**(2*m-1)
    budget=norm/(1-rho**2)**2-1-(m*a)**2
    v=[comb(m,j)*(-a)**j for j in range(m+1)]
    N=84
    K=[Q(0),Q(0)]+[x**k*k**n/(k+1) for k in range(2,N+m)]
    L=[sum(K[k+j]*c for j,c in enumerate(v)) for k in range(N)]
    fixed=abs(L[0]+m*a*L[1]) if n%2==0 else Q(0)
    ratio=x**2*(1+Q(1,N+m))**(2*n-2)
    assert ratio<1 and budget>0
    tail=(x**N*(N+m)**(n-1)*(1+a*x)**m)**2/(1-ratio)
    return R*(fixed+upper_sqrt(budget*(sum(t*t for t in L[2:])+tail)))


def weighted():
    rows=[(2,'.82','.54',3),(3,'.865','.64',2),(4,'.89','.68',2)]
    values=[estimate(n,Q(r),Q(a),m) for n,r,a,m in rows]
    assert all(x<Q(y) for x,y in zip(values,('1.818','7.998','53.536'),strict=True))
    print('ceilings in trillionths',[x*10**12//1+1 for x in values])
    return values


if __name__=='__main__':
    from inverse_kernel import ceiling
    assert ceiling(weighted)>Q(".456787260179")
