"""OpenAI Codex. Coupled derivative estimates for the fourth saturated row."""
from saturated_cross import Q,P,positive
from saturated_third import norm,times

def plus(*rows):
    return tuple(map(sum,zip(*rows)))


def coefficients(poly):
    return sum(positive(P({(i,0):v for (i,k),v in poly.items() if k==j}))
               for j in range(1+max(j for i,j in poly)))


def verify(capped=False):
    L=P({(0,1):1})+(21 if capped else 13)
    A=L*(L+1)*(L+2)*Q(1,12)
    x=P({(1,0):Q(1,10)})+Q(9,10)
    h=(8+(12+4*L)*x)*Q(1,6)
    w=2+(L+1)*x+(L+2)*(L+3)*x*x*Q(1,2)
    b=h if capped else Q(75,64)*Q(49,50)*(h-Q(9,2))
    D=A*(1+x+x*x+x*x*x)+w*(1+x)-h*(1+4*x+x*x)+Q(1,2)*(1+9*x+9*x*x+x*x*x)
    M=Q(9,2)
    q=M*(3*w-2*M*b)*w
    den=2*w+4*M*b
    eps=Q(11,64)
    assert Q(96,25)*(1+eps)==Q(9,2)
    assert (1+Q(306,100))**2<Q(33,2)
    assert Q(306,100)**2>Q(28,3)
    assert 4*(1+1/eps)*Q(33,2)/18<26
    assert Q(48)+Q(144,5)+Q(16,7)<Q(89,10)**2
    assert (Q(89,10)+Q(64,100))**2/2<46 and Q(64,100)**2>Q(4,10)
    # U squared/A <= 4.5L. Bound sqrt(T)+L/3 by Young.
    T=L*L*(L+1)*(L+1)*Q(1,3)+4*L*L*Q(1,5)+Q(4,7)
    tests=[A*Q(361,1000)-Q(9,2)*L,
           Q(9,2)*L*A-Q(21,20)*T-21*L*L*Q(1,9),
           h-Q(9,2),w-14*b, q-3*w*den,
           (D-26-46-13-(6+2*L)*Q(1,3)-Q(9,2)*L-Q(2,3)*b)*den-2*q]
    return sum(coefficients(t) for t in tests)


if __name__=='__main__':
    assert __debug__
    print(verify()+verify(True))


def identity(p,r,y,z,j):
    def sc(a,b):
        return times((a,0),b)
    x=r*r
    L=2*p+1
    A=Q(L*(L+1)*(L+2),12)
    w=2+(L+1)*x+Q((L+2)*(L+3),2)*x*x
    h=(8+(12+4*L)*x)/6
    D=A*(1+x+x*x+x*x*x)+w*(1+x)-h*(1+4*x+x*x)+Q(1,2)*(1+9*x+9*x*x+x*x*x)
    u=plus(sc(-L*(L+1)*x,y),sc(L,times(y,y)),sc(-2*L*r,z),sc(-2,j))
    v=plus(sc(12*x,y),sc(6,times(y,y)),sc(-12*r,z),sc(4,j))
    m2=1-norm(plus((x,0),sc(2,y)))
    d=plus(z,sc(-2*r,y))
    m3=1+3*x-3*norm(plus((x,0),y))-norm(plus((-r**3,0),sc(3,d)))
    f=plus(z,sc(-3*r,y))
    m4=1+8*x-8*norm(plus((-r**3,0),f))-norm(plus((x*x,0),v))
    charge=w*(m2+4*norm(y))-h*(m3+3*norm(y)+9*norm(d))
    charge+=(m4+8*norm(f)+norm(v))/2+(6+2*L)*x*x*times(y,y)[0]+norm(u)/A
    assert (A*A-norm(plus((A*x*x,0),u)))/A==(1-x)*D-charge


if __name__=='__main__':
    for p in range(2,20):
        for i in range(11):
            for a in range(-2,3):
                for c in range(-2,3):
                    identity(p,Q(i,10),(Q(a,3),Q(c,4)),(Q(c,5),Q(i,6)),(Q(a,9),Q(i+c,9)))
    print(18*11*25,'identities passed')
