"""Two negative fives with a common endpoint, disjoint from a seven."""
from itertools import product, combinations_with_replacement
from fractions import Fraction as F
from seven import blocks,det,minor,RECORD,ceiling


def cores():
    types=list(product((-1,3),repeat=2))
    for u in types:
        for v,w in combinations_with_replacement(types,2):
            if any((-1,-1) not in (u,x) for x in (v,w)): continue
            alt=(u[::-1],*sorted([v[::-1],w[::-1]]))
            if (u,v,w)>alt: continue
            for g in (-5,-1,3):
                if g==-5 and (-1,-1) not in (v,w): continue
                yield (u,v,w,g),[[23,7,u[0],v[0],w[0]],[7,23,u[1],v[1],w[1]],
                                [*u,23,-5,-5],[*v,-5,23,g],[*w,-5,g,23]]


def upper(key,A):
    B=[[a-1 for a in row] for row in A]
    for matrix in A,B:
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,6))
    d=det(B)
    T=[[(-1)**(i+j)*det(minor(B,i,j)) for j in range(5)] for i in range(5)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    allowed=list(product((-1,3),(-1,3),(-5,-1,3),(-5,-1,3),(-5,-1,3)))
    tests=[]
    for r in product((4,7,10),repeat=5):
        u=min(q([10*a-b for a,b in zip(y,r)]) for y in allowed)
        tests.append((u,q(r)+100*sum(map(sum,T))))
    D=det(A)
    cap=D*blocks(14)[0][0]
    for k in (16,18):
        cap=400*cap
        for h,w,p in blocks(k):
            if h*D<=cap:
                break
            a,b=w.numerator,w.denominator
            s=max(a*u-b*v for u,v in tests)
            cap=max(cap,h*d*max(0,1-F(s,b*500*d))**5)
    return cap


if __name__=='__main__':
    for key,A in cores():
        cap=upper(key,A)
        print(key,ceiling(cap),cap<RECORD**2)
