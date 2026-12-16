"""OpenAI Codex. Exact homotopy shape checks via Bernstein coefficients."""
from math import comb
from itertools import product

from local_price import labels, Q, R
from strip_width import matrix
from three_shear15 import EDGES, I, ROT, S
from transport import candidate, W


def plus(a, b):
    result = list(a)+[S(0)]*max(0,len(b)-len(a))
    for i, x in enumerate(b):
        result[i] = result[i]+x
    return result


def times(a, b):
    result = [S(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] = result[i+j]+x*y
    return result


def polynomial(weights, pattern):
    signed = [Q(weights[abs(i)]*(1 if i>0 else -1),10**6) for i in pattern]
    shear = matrix(signed)
    delta = [[shear[i][j]-sum(R*a*a*(-y,x)[i]*(-y,x)[j]
                             for a,(x,y) in zip(signed,ROT))
              for j in range(2)] for i in range(2)]
    A = [[[I[i][j], delta[i][j]] for j in range(2)] for i in range(2)]
    det = plus(times(A[0][0], A[1][1]), [-t for t in times(A[0][1], A[1][0])])
    sides = []
    for u,v in EDGES:
        x = plus([t*u for t in A[0][0]], [t*v for t in A[0][1]])
        y = plus([t*u for t in A[1][0]], [t*v for t in A[1][1]])
        sides.append(plus(times(x,x),times(y,y)))
    P = times(times(sides[0],sides[1]),sides[2])
    diff = plus(times(det,det),[-t for t in P])
    assert diff[0].sign() == 0
    return det, diff[1:]


def bernstein(poly):
    degree = len(poly)-1
    return [sum(poly[k]*Q(comb(j,k),comb(degree,k)) for k in range(j+1))
            for j in range(degree+1)]


def certify(coeffs, depth=0):
    if all(c.sign() >= 0 for c in coeffs):
        return 1
    assert depth < 14 and coeffs[0].sign() >= 0 and coeffs[-1].sign() >= 0
    left, right = [], []
    row = coeffs
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(a+b)/2 for a,b in zip(row,row[1:])]
    return certify(left,depth+1)+certify(list(reversed(right)),depth+1)


if __name__ == '__main__':
    assert __debug__
    patterns = {p for row in labels().values() for p in product(*(t|{0} for t in row))}
    assert len(patterns) == 106
    for weights in (W,candidate,[0,6336,9351,7224,1121,3409,3123,-1219]):
        totals = 0
        for p in patterns:
            det, diff = polynomial(weights,p)
            assert all(c.sign() > 0 for c in bernstein(det))
            totals += certify(bernstein(diff))
        print(len(patterns),totals,flush=True)
