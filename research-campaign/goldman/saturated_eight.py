"""OpenAI Codex. Low derivative terms at valence four for the fourth coefficient."""
from saturated_cross import Q,P,positive
from itertools import permutations
from math import prod


def certify():
    r=P({(1,0):Q(9,100),(0,0):Q(91,100)})
    x=r*r
    A=Q(165,2)
    w=2+10*x+66*x*x
    h=Q(4,3)+8*x
    D=A*(1+x+x*x+x*x*x)+w*(1+x)-h*(1+4*x+x*x)+Q(1,2)*(1+9*x+9*x*x+x*x*x)
    c=(h-Q(63,20))*Q(3,2)
    b=c*Q(49,50)*Q(17,20)
    extra4=c*(Q(17,20)-Q(25,32))*Q(64,5)
    extra5=c*(Q(17,20)-Q(21,25))*Q(100,6)
    t=Q(1,5)
    fee=18+Q(20,3)*b*x*(1+(-1)*x)+(1+1/t)*(Q(81)/A+18+extra4+4*extra5)*(1+(-1)*x)*Q(1,9)
    lower=(D-fee)*b
    q=w*w*Q(1,4)
    tests=[3*h-9-2*b,b,8+(-1)*b,h-b,q-2*w*b,lower-2*q]
    M=[[P() for i in range(4)] for j in range(4)]
    def add(c,u):
        for i,v in enumerate(u):
            for j,z in enumerate(u):
                M[i][j]+=c*v*z*b
    for k in range(2,6):
        M[k-2][k-2]=lower*(2*k-1)-4*q*k*k*Q(1,k+1)-4*w*x*b*Q(1,k+2)
    add(Q(4,3)*w-Q(16,3)*b+3*h-24*x*x,[1])
    add(9*(h-b),[-2*r,1])
    add(-4,[-3*r,1])
    add(-(1+t)/2,[12*x,-12*r,4])
    add(-(1+t)/A,[-90*x,-18*r,-2])
    add(w,[r,-1])
    add((-1-t)*extra4,[x,-2*r,1])
    add((-1-t)*extra5,[0,x,-2*r,1])
    for n in range(1,5):
        tests.append(sum((-1)**sum(a>d for i,a in enumerate(p) for d in p[i+1:])*prod(M[i][j] for i,j in enumerate(p))
                         for p in permutations(range(n))))
    assert Q(21,20)*(2700+Q(324,5)+Q(4,7))+21*9 < Q(81,2)*A
    assert Q(4,25)*Q(46,25)**2*A > Q(81,2)
    assert Q(7,6)*Q(3,4)>Q(17,20)
    return sum(positive(poly) for poly in tests)


if __name__=='__main__':
    assert __debug__
    print(certify(),"polynomial coefficients passed")
