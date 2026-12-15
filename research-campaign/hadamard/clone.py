"""Order 23. Gram determinant maxima by partitions and a forced-pair bound."""
from fractions import Fraction as F
from math import isqrt, prod

from pair import RECORD


def partitions(n, lowest=1):
    if n == 0:
        yield ()
        return
    for first in range(lowest, n+1):
        for rest in partitions(n-first, first):
            yield (first,) + rest


def block(p):
    w = sum((F(i,20+4*i) for i in p), F(0))
    h = 20**(sum(p)-len(p))*prod(20+4*i for i in p)*(1-w)
    assert h.denominator == 1
    return int(h), w


def ceiling(sq):
    return isqrt(int(sq))//2**22


def pair_bound(g, p):
    k = (23+g)//2
    l = 23-k
    assert k % 2 == 1 and k+l == 23
    c = F(2,max(k,l))
    h, w = block(p)
    if h <= 0:
        return 0
    # Complete the square in the weighted sum of the half-sum products.
    v = max(w/k, w*(1/F(k)+c) - c*c*k*(1-w)/4)
    assert 0 <= v < 2
    return 4*k*l*h*(1-v/2)**2


def verify():
    parts = [list(partitions(n)) for n in range(24)]
    # Independent partition counts by ascending-part recurrence.
    counts = [1]+[0]*23
    for i in range(1,24):
        for j in range(i,24):
            counts[j] += counts[j-i]
    for n, ps in enumerate(parts):
        assert len(set(ps)) == len(ps) == counts[n]
        assert all(sum(p) == n and tuple(sorted(p)) == p and all(i>0 for i in p) for p in ps)
    maxima = [max(block(p)[0] for p in ps) for ps in parts]
    assert all(maxima[n] > 400*maxima[n-2] for n in range(2,24))
    assert 400*448*maxima[19] < RECORD**2
    print('block partitions',sum(counts),'global normalized cap', ceiling(maxima[23]))
    print('cloning threshold for forced edge', ceiling(400*448*maxima[19]))
    values = range(-21,23,4)
    caps = {}
    for g in values:
        if abs(g) < 9:
            continue
        k, l = (23+g)//2, (23-g)//2
        c = F(2,max(k,l))
        for x in values:
            for y in values:
                a, b = (x+y)//2, (x-y)//2
                assert F(a*a,k) + F(b*b,l) >= F(1,k)+c*(a+1)
        bound, p = max((pair_bound(g,p),p) for p in parts[21])
        assert bound < RECORD**2
        caps[g] = ceiling(bound)
        print('product',g,'cap',caps[g],'blocks',p)
    assert max(caps.values()) == 647188051


if __name__ == '__main__':
    verify()
