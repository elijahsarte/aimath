"""OpenAI Codex. Recursive denominators for angular projection bounds."""
from inverse_kernel import Q,upper_sqrt,R,ceiling

ROWS=[
    (8218562,-9215228,5950842,-1730763,-846020,730345),
    (8628266,-8919485,2487534,59226,454732,69048),
    (8898471,-9241351,4649701,-961148,749834,-191684),
]


def estimate(n,row):
    rho,*data=[Q(t,10**7) for t in row]
    assert __debug__ and n in (2,3,4) and R<rho<1
    coeff=[Q(1)]
    budget=1/(1-rho**2)**2
    for a in data:
        assert abs(a)<1
        q=coeff+[Q(0)]
        coeff=[b+a*c for b,c in zip(q,q[::-1],strict=True)]
        budget/=1-a*a
    assert coeff[0]==1
    budget-=1+coeff[1]**2
    N=84
    m=len(data)
    x=R/rho
    K=[Q(0),Q(0)]+[x**k*k**n/(k+1) for k in range(2,N+m)]
    L=[sum(K[k+j]*c for j,c in enumerate(coeff)) for k in range(N)]
    fixed=abs(L[0]-coeff[1]*L[1]) if n%2==0 else Q(0)
    ratio=x**2*(1+Q(1,N+m))**(2*n-2)
    assert ratio<1 and budget>0
    factor=sum(abs(c)*x**j for j,c in enumerate(coeff))
    tail=(x**N*(N+m)**(n-1)*factor)**2/(1-ratio)
    return R*(fixed+upper_sqrt(budget*(sum(t*t for t in L[2:])+tail)))


def kernel():
    values=[estimate(n,row) for n,row in enumerate(ROWS,2)]
    assert all(x<Q(y) for x,y in zip(values,('1.812','7.973','53.505'),strict=True))
    print('ceilings in trillionths',[x*10**12//1+1 for x in values])
    return values


if __name__=='__main__':
    assert ceiling(kernel)>Q('.456977355309')
