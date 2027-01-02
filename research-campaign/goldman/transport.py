"""Exact normalized Goodman moment gap. Standalone, Python 3."""
from fractions import Fraction as F
from math import factorial as fac
from itertools import product


def check():
    count = 0
    for p in range(2, 7):
        xs = [k*k for k in range(1, p+1)]
        for n, t, r in product([p+1, 2*p], [1, 5], [0, 2]):
            m = n+t
            def weights(j):
                return [F(2*k*fac(j+p)*k**(2*r),
                          fac(p+k)*fac(p-k)*fac(j-p-1)*(j*j-k*k))
                        for k in range(1, p+1)]
            v, w = weights(n), weights(m)
            def R(x):
                return F(n*n-x, m*m-x)
            for b in product(range(3), repeat=p):
                if not any(b):
                    continue
                def mean(coeff):
                    a = [u*h for u, h in zip(coeff, b)]
                    return sum(x*y for x, y in zip(xs, a))/sum(a)
                u, z = mean(v), mean(w)
                def gap(a, c):
                    return (u-a)*(c-u)*(R(a)-R(c))/((c-u)*R(a)+(u-a)*R(c))
                a, c = next((a, c) for a, c in zip(xs, xs[1:]) if a <= u <= c)
                lo, hi = gap(a, c), gap(xs[0], xs[-1])
                support = [x for x, h in zip(xs, b) if h]
                assert 0 <= lo <= u-z <= hi
                assert (lo == u-z) == (max(support)-min(support) <= c-a and
                                      set(support) <= {a, c})
                assert (hi == u-z) == (set(support) <= {1, p*p})
                count += 1
    assert count == 8*sum(3**p-1 for p in range(2, 7))
    print(count, 'normalized gaps and both equality cases passed')


if __name__ == '__main__':
    check()
