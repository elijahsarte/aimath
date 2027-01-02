"""OpenAI Codex. Exact finite checks of the two hook covariance bounds."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
from rational_denominator_range import weights


def elementary(x, s):
    return sum(map(prod, combinations(x, s)))


def complete(x, m):
    return sum(map(prod, combinations_with_replacement(x, m)))


def simplex(x, m, i, j):
    """Expand the simplex average by the multinomial theorem."""
    d = len(x)
    total = 0
    for terms in combinations_with_replacement(range(d), m-1):
        r = [terms.count(k) for k in range(d)]
        ways = factorial(m-1)//prod(map(factorial, r))
        r[i] += 1
        r[j] += 1
        moment = Q(factorial(d-1)*prod(map(factorial, r)), factorial(d+m))
        total += ways*moment*prod(x[k] for k in terms)
    return total


def identities():
    checks = 0
    for p in range(2, 6):
        d = 2*p
        for x in (tuple(Q(i-p, p) for i in range(d)), (1,)*(d-1)+(-1,), (1,)*d):
            for m in range(1, 5):
                pairs = []
                for i, j in combinations(range(d), 2):
                    hij = complete(x+(x[i], x[j]), m-1)
                    assert hij == simplex(x, m, i, j)*m*(d+m)*comb(d+m-1, m)
                    pairs.append(((x[i]-x[j])**2*hij, x[:i]+x[i+1:j]+x[j+1:]))
                for s in range(1, p):
                    h = sum((-1)**i*elementary(x, s-i)*complete(x, m+i)
                            for i in range(s+1))
                    centered = d*(m+s)*h-m*(d-s)*elementary(x, s)*complete(x, m)
                    assert centered == -sum(c*elementary(y, s-1) for c, y in pairs)
                    checks += 1
    return checks


def matching():
    for s in range(1, 7):
        for ts in combinations_with_replacement((Q(i, 7) for i in range(8)), s):
            a, b = 0, 1
            for t in ts:
                u, v = t*a+(1-t*t)*b, t*b
                assert a*a+b*b-u*u-v*v == (1-t*t)*(a-t*b)**2
                a, b = u, v
            assert a == sum((1-t*t)*prod(ts[:i]+ts[i+1:]) for i, t in enumerate(ts))
            assert 0 <= a <= 1


def scalar():
    checks = 0
    for p in range(2, 50):
        d, v = 2*p, p-2
        assert p**2*(p+1)*(d+1)-(d-1)**2*(3*p-1) == 2*v**4+7*v**3+11*v**2+17*v+15
        for s, m in product(range(p), (*range(1, p+1), p+1, 3*p, 21*p)):
            t = comb(d, s)*comb(d+m-1, m)
            f = Q(m*(d+m), d*(m+s))
            mu = Q(m*(d-s), d*(m+s))
            lam = Q(m*(p+1), d*(m+p-1))
            transfer, goodman = weights(p, d, p-s, p+m)
            assert transfer == t*mu
            c = Q(2*(p-s), d+m-s)-Q(p-1-s, m+p-1)
            assert c == Q(2, d+m-s)+Q((p-1-s)*(m+s-2), (d+m-s)*(m+p-1))
            assert goodman == t*(f*c+mu-lam)
            a = Q(2*(d-s), d*(d+1))
            b = Q(2*s*(d-s), d*(d-1)*(m+1))
            if s == 0:
                assert c == Q(m*(p+1), (d+m)*(m+p-1)) > 0
            else:
                assert a == Q(s*(d-s)*4*comb(d, 2), d*(d-1)*s*d*(d+1))
                if m <= p:
                    assert a < c
                if m >= p:
                    assert b < Q(2, d+m-s) <= c
            checks += 1
    return checks


if __name__ == '__main__':
    assert __debug__
    matching()
    print('hook identities', identities(), 'scalar checks', scalar())
