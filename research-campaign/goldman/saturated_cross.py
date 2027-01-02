"""OpenAI Codex. Joint cubic loss certificate at p=2,3."""
from saturated_third import Q,Polynomial as P
from math import comb


def positive(poly):
    n=max(i for i,j in poly)
    assert all(j==0 for i,j in poly)
    nums=[sum(v*comb(n-i,d-i) for (i,j),v in poly.items() if i<=d)
          for d in range(n+1)]
    assert min(nums)>0,nums
    return len(nums)


def check(p):
    L=2*p+1
    A=Q(L*(L+1),3)
    x=P({(1,0):1})
    w=1+(L+2)*x
    t=Q(1,100)
    b=Q(25,32)*(1-t)
    D=A*(1+x+x*x)+w*(1+x)-Q(2,3)*(1+4*x+x*x)-4*b/t/30*x*(1+(-1)*x)
    q=w*w*(1/b)
    y=Q(4,3)*q-Q(16,3)*w+w*x+4*w-2+4*b*(Q(4,3)+9*x)-24*x+4*L*L/A*x
    z=Q(9,4)*q+Q(4,5)*w*x+9*b-6+4/A
    c=(12-18*b+4*L/A)**2*x
    return sum(positive(poly) for poly in [D-Q(1,2)*q,3*D-y,5*D-z,(3*D-y)*(5*D-z)-c])


if __name__=='__main__':
    assert __debug__
    print([check(p) for p in (2,3)])


def uniform():
    L=P({(0,1):1})+5
    A=L*(L+1)*Q(1,3)
    x=P({(1,0):1})
    w=1+(L+2)*x
    t=Q(1,100)
    b=Q(25,32)*(1-t)
    D=A*(1+x+x*x)+w*(1+x)-Q(2,3)*(1+4*x+x*x)-4*b/t/30*x*(1+(-1)*x)
    q=w*w*(1/b)
    y=Q(4,3)*q-Q(16,3)*w+w*x+4*w-2+4*b*(Q(4,3)+9*x)-24*x
    z=Q(9,4)*q+Q(4,5)*w*x+9*b-6
    c=(A*(12-18*b)+4*L)*(A*(12-18*b)+4*L)*x
    Y=A*(3*D-y)-4*L*L*x
    Z=A*(5*D-z)-4
    terms=0
    for poly in [D-Q(1,2)*q,Y,Z,Y*Z-c]:
        for j in range(1+max(m for n,m in poly)):
            terms+=positive(P({(n,0):v for (n,m),v in poly.items() if j==m}))
    return terms


if __name__=='__main__':
    print(uniform(),'uniform polynomial coefficients passed')
