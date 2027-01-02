"""Order 23. Exclude every three-edge graph of absolute product 7 via cloning."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from clone import RECORD, block, partitions, ceiling

VALUES = (-5, -1, 3, 7)


def minor(matrix,i,j):
    return [row[:j]+row[j+1:] for row in matrix[:i]+matrix[i+1:]]


def det(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**i*x*det(minor(matrix,0,i)) for i,x in enumerate(matrix[0]))


def tangents(matrix):
    """Lower affine functions of W for the trace of fractional Schur loss."""
    n = len(matrix)
    d = det(matrix)
    assert all(det([row[:k] for row in matrix[:k]]) > 0 for k in range(1,n+1))
    adj = [[(-1)**(i+j)*det(minor(matrix,i,j)) for j in range(n)] for i in range(n)]
    sums = {}
    for x in product(VALUES,repeat=n):
        cost = sum(x[i]*x[j]*adj[i][j] for i in range(n) for j in range(n))
        sums[sum(x)] = min(cost,sums.get(sum(x),cost))
    for t in range(10,41,2):
        c = F(t,1000)
        low = min(F(b,d)-2*c*s for s,b in sums.items())
        yield low,c*c*sum(map(sum,matrix))


@lru_cache(None)
def blocks(m):
    return sorted(((h,w,p) for p in partitions(m) for h,w in [block(p)] if h>0),
                  reverse=True)


def family(kind):
    if kind in ('triangle','wedge'):
        for x in ((7,) if kind=='triangle' else VALUES):
            yield [[23,7,7],[7,23,x],[7,x,23]]
    elif kind == 'matching':
        yield [[23,7],[7,23]]
    else:
        for a,b,c in product(VALUES,repeat=3):
            if kind == 'star' and a<=b<=c:
                yield [[23,7,7,7],[7,23,a,b],[7,a,23,c],[7,b,c,23]]
            if kind == 'path' and a<=c:
                yield [[23,7,a,b],[7,23,7,c],[a,7,23,7],[b,c,7,23]]


def pair_cap(w,p):
    # A fractional determinant loss of at least v on a single pair.
    v = (4*w-1)/15
    assert 0 <= v < F(1,5)
    return 480*(1-v)


def matching(h,w,p):
    cap = pair_cap(w,p)
    if h*cap**3 < RECORD**2:
        return h*cap**3
    assert p in ((3,3,3,4,4),(2,3,4,4,4))
    assert F(49,100) <= w <= F(51,100)
    # A nonzero half-difference loses an extra >= 2/(15*24).
    mixed = h*cap**2*(cap-F(480,180))
    # If the half-differences vanish and one half-sum differs from -1,
    # its weighted deviation is >= 4/24 unless it pays the quadratic gap.
    delta = min(F(32,15*24), (1-2*w+F(4,24))**2/(15*(1-w)))
    assert 1-2*w+F(4,24)>0
    changed = h*cap**2*(cap-480*delta)
    # All cross entries to the complementary blocks equal -1.
    assert min(abs(x-w/(1-w)) for x in VALUES) >= F(19,10)
    uniform = h*cap**3*(1-F(19,230)**2)
    return max(mixed,changed,uniform)


def verify():
    for x,y in product(VALUES,repeat=2):
        a,b = (x+y)//2,(x-y)//2
        assert a*a >= 1+2*(a+1)-4*(b!=0)
        if b:
            assert b*b>=4
        elif a not in (-1,3):
            assert a*a >= 1+2*(a+1)+32

    for kind, count in [('triangle',1),('star',20),('path',40),('wedge',4),('matching',1)]:
        extra = {'wedge':1,'matching':2}.get(kind,0)
        tested = 0
        worst = 0
        for matrix in family(kind):
            tested += 1
            k = len(matrix)
            d = det(matrix)
            opts = list(tangents(matrix))
            for level in (2,1,0):
                # Removing 2*level nondesignated indices costs 400^level.
                m = 23-k-2*extra-2*level
                coarse = d*480**extra*400**level
                if coarse*blocks(m)[0][0] < RECORD**2:
                    continue
                assert level<2
                for h,w,p in blocks(m):
                    if coarse*h < RECORD**2:
                        break
                    if kind=='matching':
                        bound = matching(h,w,p)*400**level
                    else:
                        loss = max(w*u-(1-w)*v for u,v in opts)
                        assert 0<=loss<k
                        bound = 400**level*h*d*(1-loss/k)**k*pair_cap(w,p)**extra
                    assert 0<bound<RECORD**2,(kind,matrix,p,bound)
                    worst = max(worst,ceiling(bound))
        assert tested==count
        print(kind,tested,'largest normalized cap among cases requiring projection',worst)


if __name__ == '__main__':
    verify()
