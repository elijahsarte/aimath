"""Positive-score certificates for recursive substitution into C5."""
from functools import cache
from itertools import product

from cographs import certify
from forest import tails
from forest_envelope import lower
from overlap import determinant


@cache
def vertices(n):
    witness = {(a, b): p for p, a, b in tails(n)}
    return [(a, b, witness[a, b]) for a, b in lower(witness)]


def representatives(n):
    # A largest child first, then quotient its stabilizer and tied rotations.
    for i in range((n+4)//5, n-3):
        for j in range(1, min(i, n-i-3)+1):
            for k in range(1, min(i, n-i-j-2)+1):
                for l in range(1, min(i, n-i-j-k-1)+1):
                    m = n-i-j-k-l
                    if not j <= m <= i:
                        continue
                    sizes = (i, j, k, l, m)
                    for row in product(*map(vertices, sizes)):
                        key = tuple(zip(sizes, row))
                        if any(key > seq[t:]+seq[:t] for seq in (key, key[::-1])
                               for t in range(5) if seq[t][0] == i):
                            continue
                        yield row


@cache
def fixed(n, cycles):
    """Count labeled tuples fixed by a permutation with these cycle lengths."""
    if not cycles:
        return int(n == 0)
    length, *rest = cycles
    return sum(len(vertices(i))*fixed(n-length*i, tuple(rest))
               for i in range(1, (n-sum(rest))//length+1))


def cycle(a, b, c, d, e, x, y, z, u, v, sign):
    # Diagonal a..e, both off-diagonal entries in row i equal sign*x_i.
    p = a*b-x*y
    q = c*p-y*z*a
    r = d*q-z*u*p
    h = e*r-u*v*q-v*x*(b*c*d-y*z*d-z*u*b)+sign*2*x*y*z*u*v
    return p, q, r, h


def direct(parts):
    labels = [(i, j) for i, part in enumerate(parts)
              for j, size in enumerate(part) for _ in range(size)]
    matrix = [[6 if x == y else int(l == r or (l[0]-r[0]) % 5 in (1, 4))
               for y, r in enumerate(labels)] for x, l in enumerate(labels)]
    return (determinant(matrix),
            -determinant([row+[1] for row in matrix]+[[1]*len(labels)+[0]]))


def check(n):
    chain = lower((a, b) for _, a, b in tails(n))
    counts = [0]*4
    best = ()
    for row in representatives(n):
        (a,x,_), (b,y,_), (c,z,_), (d,u,_), (e,v,_) = row
        p, q, r, h = cycle(a,b,c,d,e,x,y,z,u,v,1)
        k = h-cycle(a-x,c-z,e-v,b-y,d-u,x,z,v,y,u,-1)[3]
        if n <= 10:
            assert direct([t[2] for t in row]) == (h, k)
        if min(p, q, r, h) <= 0:
            counts[3] += 1
            continue
        assert k > 0
        counts[certify(chain, h, k)] += 1
        best = max(best, (4*h-k, row, h, k))
    # Burnside: identity, four nontrivial rotations and five reflections.
    assert 10*sum(counts) == (fixed(n, (1,)*5) + 4*fixed(n, (5,))
                              + 5*fixed(n, (1, 2, 2)))
    score, row, h, k = best
    parts = tuple(t[2] for t in row)
    assert direct(parts) == (h, k)
    return counts, score, parts


if __name__ == "__main__":
    print("order below equal chord infeasible maximum witness")
    for order in range(5, 24):
        counts, score, parts = check(order)
        print(order, *counts, score, parts)
