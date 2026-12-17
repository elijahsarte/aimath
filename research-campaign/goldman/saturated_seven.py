"""OpenAI Codex. Exact Hermitian coefficient checks for p=3, n=7."""
from saturated_cross import P,Q,positive
from math import comb


def pd(M):
    n=len(M)
    for i in range(n):
        assert M[i][i]>0,(i,float(M[i][i]))
        for j in range(i+1,n):
            for k in range(i+1,n):
                M[j][k]-=M[i][k]*M[j][i]/M[i][i]


def bernstein(M):
    degree=max(i for row in M for entry in row for i,j in entry)
    for d in range(degree+1):
        pd([[sum(v*comb(degree-i,d-i) for (i,j),v in entry.items() if i<=d)
             for entry in row] for row in M])
    return degree+1


def check(left=Q(92,100),fee=5):
    r=P({(1,0):1-left})+left
    x=r*r
    w=2+8*x+45*x*x
    h=(8+40*x)*Q(1,6)
    D=42*(1+x+x*x+x*x*x)+w*(1+x)-h*(1+4*x+x*x)+Q(1,2)*(1+9*x+9*x*x+x*x*x)
    b=(h-3)*Q(3,2)
    q=w*w*Q(1,4)
    n=10
    M=[[P() for _ in range(n)] for _ in range(n)]
    def add(c,u,k=0):
        for i,v in enumerate(u):
            for j,z in enumerate(u):
                M[i+k][j+k]+=c*v*z*b
    for k in range(2,n+2):
        M[k-2][k-2]=(D-fee)*(2*k-1)*b-4*q*k*k*Q(1,k+1)-4*w*x*b*Q(1,k+2)
    add(Q(4,3)*w-Q(16,3)*b+3*h-20*x*x,[1])
    add(9*(h-b),[-2*r,1])
    add(-4,[-3*r,1])
    add(-Q(1,2),[12*x,-12*r,4])
    add(-Q(1,42),[-56*x,-14*r,-2])
    for j in range(3,n+2):
        add(4*w*Q(1,j+1),[-1*r,1],j-3)
    for j in range(4,n+2):
        add(-24 if j>4 else -Q(359,25),[x,-2*r,1],j-4)
    add(-96,[1],n-2)
    add(-288,[1],n-1)
    tests=[b,q-w*b,(D-fee-17)*b-2*q]
    assert 17*(2*(n+2)-1)>384
    return bernstein(M),sum(positive(poly) for poly in tests)


if __name__=='__main__':
    assert __debug__
    print(check())


def errors():
    # Supremum norms of linear and nonlinear terms, normalized
    assert Q(56**2,3)+Q(14**2,5)+Q(4,7)<33**2
    assert Q(144,3)+Q(144,5)+Q(16,7)<9**2
    assert Q(4,3)+9*(Q(1,5)+Q(4,3))<3*Q(9,4)**2
    assert Q(17,5)**2/6<Q(7,5)**2
    assert Q(16,3)<Q(231,100)**2
    assert Q(220**2,60)<29**2
    def diff(a,b):
        return 2*a*b+b*b/60
    cost=29+diff(33,Q(7,3))/42+diff(9,Q(2))/2
    cost+=44*diff(Q(231,200),Q(21,100))
    cost+=20*diff(Q(231,100),Q(7,5))+8*diff(Q(231,100),Q(9,4))
    assert cost<300
    assert (42*(1+Q(17,20))-Q(7,3))**2*Q(3,20) > (
        Q(56**2,3)*Q(17,20)**2+Q(196,5)*Q(17,20)+Q(4,7))
    return cost


if __name__=='__main__':
    print('nonlinear charge below 300:',errors())
