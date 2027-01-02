"""OpenAI Codex. Exact hook division and projection budget checks."""
from math import comb,factorial
from itertools import combinations_with_replacement


def plus(a,b):
    return (a[0]+b[0],a[1]+b[1])


def times(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])


def mul(a,b):
    c=[(0,0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=plus(c[i+j],times(x,y))
    return c


def M(N,j,t):
    return comb(t+j-1,j)*comb(N+t-1,t+j)


def division(nodes,t):
    N=len(nodes)
    Q=[(1,0)]
    h=[(1,0)]+[(0,0)]*(t+N)
    for x in nodes:
        Q=mul(Q,[(-x[0],-x[1]),(1,0)])
        for i in range(1,t+N+1):
            h[i]=plus(h[i],times(x,h[i-1]))
    product=mul(Q,[(0,0)]+h[t-1::-1])
    assert product[N+1:]==[(0,0)]*(t-1)+[(1,0)]
    for j in range(N+1):
        a,b=product[N-j]
        e=(0,0)
        for i in range(j+1):
            e=plus(e,times(Q[N-j+i],h[t+i]))
        assert (a,b)==(-e[0],-e[1])
        assert a*a+b*b<=M(N,j,t)**2
        if all(x==(1,0) for x in nodes):
            assert (a,b)==((-1)**(j+1)*M(N,j,t),0)
    assert product[0]==(0,0)


def budget(p,k,t):
    n=p+t
    N=2*p
    H=comb(N+t-1,t-1)
    ans=2*H*comb(N,p-k)
    for j in (p-k,p+k):
        assert M(N,j,t)*(t+j)==H*comb(N,j)*(N-j)
        if j:
            assert M(N,j,t)+M(N,j-1,t+1)==comb(N,j)*comb(N+t-1,t)
        ans+=M(N,j,t)
    assert ans*factorial(p-k)*factorial(p+k)*factorial(t-1)*(n*n-k*k)==2*n*factorial(n+p)


if __name__=='__main__':
    assert __debug__
    a=b=0
    for p in range(1,6):
        for nodes in combinations_with_replacement([(1,0),(-1,0),(0,1),(0,-1)],2*p):
            for t in (1,2,5,11):
                division(nodes,t)
                a+=1
    for p in range(1,61):
        for k in range(1,p+1):
            for t in (*range(1,21),3*p,100):
                budget(p,k,t)
                b+=1
    print(a,'Gaussian division systems and',b,'paired budgets passed')
