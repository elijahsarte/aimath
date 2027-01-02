"""Exact shifted Schur cap with a fourth row, fixing 7,-5,-1 core."""
from fractions import Fraction as F
from itertools import product
from mixed import data
from seven import blocks, ceiling, det, minor, RECORD


def extend(x):
    core = data(75)[0]
    return [row + [c] for row,c in zip(core,x)] + [list(x)+[23]]


def test(A):
    n = 4
    B = [[x-1 for x in row] for row in A]
    d = det(B)
    for matrix in (A,B):
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,5))
    T = [[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    allowed = [x+(c,) for x in data(75)[1] for c in (-1,3)]
    tests = []
    for r in product((5,7,9),repeat=n):
        u=min(q([10*a-b for a,b in zip(x,r)]) for x in allowed)
        v=q(r)+100*sum(map(sum,T))
        tests.append((u,v))
    cap=det(A)*blocks(15)[0][0]
    for k in (17,19):
        cap=400*cap
        for h,w,_ in blocks(k):
            if h*det(A)<=cap:
                break
            a,b=w.numerator,w.denominator
            s=max(a*u-b*v for u,v in tests)
            cap=max(cap,h*d*max(0,1-F(s,b*100*n*d))**n)
    return cap


if __name__ == '__main__':
    excluded=set()
    for x in data(75)[1]:
        if -5 in x:
            cap=test(extend(x))
            print(x,ceiling(cap),cap<RECORD**2)
            if cap<RECORD**2:
                excluded.add(x)
    assert excluded == {(-5,-1,-5),(-5,-1,3),(-1,-5,3)}
