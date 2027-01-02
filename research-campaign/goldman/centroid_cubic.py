"""OpenAI Codex. Exact controls for the cubic obstruction at a double pole."""
from fractions import Fraction as F
from math import comb
from centroid_product import mul


def g(p,c):
    return 1+F(p-1,2*p)*(2*c-1+c*c*F(p-2,p+2))


def gap(p,c):
    return g(p,c)-1-2*c+3*c*c


def check(p,c):
    D=comb(2*p,p-1)
    alpha=2*c/(1-c)
    d=(1+c)/(1-c)
    S=g(p,c)/(F(1,2)+alpha)
    poly=mul([comb(2*p+1,i) for i in range(p)],[F(1),2*c,c*c])
    P=[(-1)**(p-1-i)*a/D for i,a in enumerate(poly[:p])]
    P.append(S-sum(P))
    M=[sum(comb(p-i,j)*a for i,a in enumerate(P)) for j in range(4)]
    for j in range(1,4):
        sub=mul([comb(2*p-j,i) for i in range(p)],[F(1),2*c,c*c])
        assert M[j]==((-1)**(j-1)*sub[p-j]/D if p>=j else 0)
    assert M[1]==g(p,c)
    # Direct substitution z=(1-t)/(1+t) in the derivative numerator.
    v=[F(0)]*4
    for i,a in enumerate(P):
        row=mul([(-1)**j*comb(i,j) for j in range(4)],
                [comb(2*p+1-i,j) for j in range(4)])
        for j in range(4):
            v[j]+=a*row[j]
    out=mul(v,[(-d)**i*(i+1) for i in range(4)])
    assert out[0]==S and out[1]==0
    assert out[3]==2*(d-1)*(d*d-3*d+1)*S-(8*d-12)*M[2]+8*M[3]>0
    return out[3]/(8*S)


if __name__=='__main__':
    assert __debug__
    rows=0
    for p in range(2,61):
        assert gap(p,F(1,2))<0<gap(p,F(2,3))
        for k in range(11):
            check(p,F(1,2)+F(k,60))
            rows+=1
    assert gap(4,F(3,5))==0
    assert check(4,F(3,5))==F(3245,448)
    print("exact inverse cubic expansions",rows)
