"""OpenAI Codex. Rational control of the two coupled Bergman remainders for p=4."""
from saturated_third import Polynomial as P,Q

r0=Q(16,25)
M=Q(9,2)
a=Q(7,50)
b=Q(25,32)
t=Q(3,8)
Z=b*(1-t)
L=9
A=Q(30)


def moments(k,j):
    return (1+Q(j,2)*r0**(2*k+2+j)/(k+1))/(k+1+Q(j,2))


def certify(left,right):
    r=left
    x=right
    small=1+11*r
    w=1+11*x
    W=w+Q(2,5)*b*(1/t-1)*x
    U=W*(1+a)
    G=W*(1+1/a)*x
    def q(k):
        return U*M*moments(k,1)-Z*M*M*moments(k,2)
    D=A*(1+r+r*r)+small*(1+r)-Q(2,3)*(1+4*r+r*r)
    # Fixed left endpoint in the positive loss, and right endpoint
    # for adverse terms. Coefficient monotonicity is checked below.
    assert U>2*Z*M and small>2*M
    assert D>2*w*M-2*M*M
    Y=16*q(2)-Q(16,3)*U+G+4*w-2+4*Z*(Q(4,3)+4*x)-24*r+4/A*L*L*x
    B=36*q(3)+Q(4,5)*G+9*Z-6+4/A
    C=(12-12*Z+4*L/A)**2*x
    assert 16*M*moments(2,1)>Q(16,3)
    assert 3*D>Y and 5*D>B and (3*D-Y)*(5*D-B)>C,(left,right,float(D),float(Y/3),float(B/5))
    # Clear (k+1)(k+1.5)(k+2), shift k=4+j.
    k=P({(1,0):1})+4
    assert r0**11/2<Q(1,100)
    d=D*(2*k-1)*(k+1)*(k+Q(3,2))*(k+2)
    qmax=U*M*(k+1+Q(1,100))*(k+2)-Z*M*M*(k+1)*(k+Q(3,2))
    poly=d-4*k*k*qmax-4*G*(k+1)*(k+Q(3,2))
    assert min(poly.values())>0,(left,right,[float(z) for z in poly.values()])


if __name__=='__main__':
    assert __debug__
    assert 30**2*(1+Q(47,100))**2*Q(3,50)>4*(Q(81,3)+Q(1,5))
    for j in range(940,1000):
        certify(Q(j,1000),Q(j+1,1000))
    print('60 rational intervals passed')
