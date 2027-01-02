"""Seven and a disjoint negative five at order 23."""
from itertools import product
from fractions import Fraction as F
from seven import blocks,det,minor,RECORD,ceiling

def data():
    pairs=list(product((-1,3),repeat=2))
    for a,b in pairs:
        for c,d in pairs:
            if (a,b,c,d)!=min((a,b,c,d),(b,a,d,c),(c,d,a,b),(d,c,b,a)):
                continue
            yield (a,b,c,d), [[23,7,a,b],[7,23,c,d],[a,c,23,-5],[b,d,-5,23]]


def trials(A):
    B=[[a-1 for a in row] for row in A]
    for matrix in A,B:
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,5))
    d=det(B)
    T=[[(-1)**(i+j)*det(minor(B,i,j)) for j in range(4)] for i in range(4)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    allowed=list(product((-1,3),(-1,3),(-5,-1,3),(-5,-1,3)))
    tests=[]
    for r in product((5,7,9),repeat=4):
        cost=sorted((q([10*a-b for a,b in zip(y,r)]),y) for y in allowed)
        tests.append((cost[0][0],q(r)+100*sum(map(sum,T)),r,cost))
    return d,q,tests


def upper(A):
    d,_,tests=trials(A)
    D=det(A)
    cap=D*blocks(15)[0][0]
    low=0
    for k in (17,19):
        low=cap
        cap=400*low
        for h,w,p in blocks(k):
            if h*D<=cap:
                break
            a,b=w.numerator,w.denominator
            s=max(a*u-b*v for u,v,r,cost in tests)
            cap=max(cap,h*d*max(0,1-F(s,b*400*d))**4)
    z=F(84,69)
    return cap,max(380*low,(F(9,10)-z/40)*cap+(36+8*z-z*z/4)*low)


if __name__=='__main__':
    for key,A in data():
        cap,extra=upper(A)
        print(key,ceiling(cap),ceiling(extra),cap<RECORD**2,extra<RECORD**2)
