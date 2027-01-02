"""Finite rational tests for the third-row argument in pair_paths.md."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod

from reciprocal import goodman
from singleton_paths import inverse


def threshold(d):
    k = 3
    while 3*k*(k-1) < 8*(d+k-1):
        k += 1
    return k


def bins(j, s, k):
    """Exact counts weighted by the independent cuts, below k singleton jumps."""
    x, y = [0]*k, [1]+[0]*(k-1)
    scale = 1
    for r in range(1, s+1):
        a, b = s-r, 2*(j+r)
        x, y = ([a*(u+v) for u, v in zip(x, y)],
                [b*(u+v) for u, v in zip(x, [0]+y)])
        scale *= a+b
    return [Q(z, scale) for z in y]


def penalty(j, d, m):
    if m > d:
        return 0
    bound = min(d, (d-m)//2*Q(j+d-2, j))
    if m < 3:
        return max(0, bound+m*Q(j+d-1, j)-1)
    return max(0, bound-(m-1)*(m-2)//2)


def small(j, d):
    probs = bins(j, d, threshold(d))
    loss = sum(x*penalty(j, d, m) for m, x in enumerate(probs))
    c = comb(d-1, 2)*2**d*comb(j+d-1, d)
    return (d*d+2)*inverse(j, d)*loss/c


def tail(j, s, k):
    if s < 98:
        return sum(bins(j, s, k))
    # E[4^(-m)], with a common denominator
    x, y, scale = 0, 1, 1
    for r in range(1, s+1):
        a, b = s-r, 2*(j+r)
        x, y = 4*a*(x+y), b*(4*x+y)
        scale *= 4*(a+b)
    return Q(y*4**(k-1), scale)


def large(j, d):
    k = threshold(d)
    first = Q(2*(2*j+2*d-3), (d-1)*(2*j+d-1))*tail(j, d-1, k-1)
    second = tail(j, d-2, k)/(2*(j+d-1))
    keep = 1-tail(j, d-2, k-2)
    assert keep > 0
    return 32*d**3*(first+second)/keep


def finite():
    low = max((small(82-d, d), d) for d in range(3, 52))
    high = max((large(max(1, 82-d), d), d) for d in range(52, 1024))
    assert low[0] < Q(48, 100) and high[0] < Q(93, 100)
    print('Worst degrees in the two ranges', low[1], high[1])
    z = 3**59*Q(19, 27)**255
    assert (160*(4*17**2)**2+1)*z < 1
    assert Q(18, 17)**4 * 3**4 * Q(19, 27)**33 < 1


def paths(j, d):
    """Independent interleaving check by deleting marked jumps from each path."""
    n, k = j+d, threshold(d)
    counts = [Q(0)]*(d+1)
    single = double = pair = Q(0)
    for mask in range(1 << (d-1)):
        cuts = [0]+[r for r in range(1, d) if mask & (1 << (r-1))]+[d]
        jumps = [b-a for a, b in zip(cuts, cuts[1:])]
        w = prod(Q(2*(j+h), d-h) for h in cuts[:-1])
        ones = [i for i, x in enumerate(jumps) if x == 1]
        twos = [i for i, x in enumerate(jumps) if x == 2]
        m = len(ones)
        counts[m] += w

        def ratio(removed, factor):
            shift = 0
            for i, b in enumerate(jumps):
                v = j+cuts[i]
                if i in removed:
                    factor /= v
                    shift += b
                else:
                    factor *= Q(v-shift, v)
            return factor

        s = sum(ratio([i], Q(n-1)) for i in ones)
        q = sum(ratio([i], Q(n-2)) for i in twos)
        t = sum(ratio(pair_ids, Q((n-1)*(n-2)))
                for pair_ids in combinations(ones, 2))
        assert s >= m and q <= d and 2*t >= (m-1)*s
        assert 1-s-q+t >= -penalty(j, d, m)
        if m >= k:
            assert 4*(1-s-q+t) >= t
        if m == d:
            assert 1-s-q+t == comb(d-1, 2)
        single += w*s
        double += w*q
        pair += w*t
    assert single == 2*(n-1)*inverse(j, d-1)
    assert double == (n-2)*inverse(j, d-2)
    assert pair == 2*(n-1)*(n-2)*inverse(j, d-2)
    assert sum(counts)-single-double+pair == goodman(n-3, d-3, 3)
    assert [x/inverse(j, d) for x in counts] == bins(j, d, d+1)
    return 1 << (d-1)


if __name__ == '__main__':
    finite()
    print(sum(paths(j, d) for j in (1, 2, 17) for d in range(3, 11)),
          'direct marked path checks')
