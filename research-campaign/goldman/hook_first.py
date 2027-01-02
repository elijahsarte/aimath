"""OpenAI Codex. First-column allowance by simplex and variance estimates."""
from fractions import Fraction as Q
from hook_tail import X, Y, const, positive
from math import factorial


def power(x, n):
    y = const(1)
    for _ in range(n):
        y *= x
    return y


def geometric():
    n = X+1
    t = const(0)
    for i in range(5):
        term = const((factorial(4)//factorial(i))*2**i)
        for j in range(i):
            term *= n-j
        t += term*power(n, 4-i)
    return positive(49*(n+2)*(n+2)*t-324*(n+1)*(n+1)*power(n, 4)*24)


def pairs(p, m):
    d, s, t = 2*p, p-1, p*(2*p+1)
    a = 9*(d+m)*(2*t-(d-s)*(d+m-s))*d*(d-1)
    b = (18*d*(d-1)-7*s*(d-s))*(d+m-s)*t
    return positive(a-b)


def allowance(p):
    a = Q((p-1)*(p+1), 2*p*(2*p-1))
    return Q(7, 4) if p in (4, 5) else 2-7*a/9


def check():
    p = X+9
    blocks = [geometric(), pairs(X+6, 1), pairs(6+3*X+Y, X+2),
              positive((29*p-25)*p-21*(p+1)*(p+1))]
    assert blocks == [7, 6, 21, 3]
    print('polynomial checks', len(blocks), 'positive coefficients', sum(blocks))
    for p in range(3, 9):
        d = 2*p
        a = Q((p-1)*(p+1), d*(d-1))
        assert 3*(29*p-25) > 7*(p+1)**2
        assert allowance(p) <= 2-7*a/9
        for m in (1, 2):
            cap = Q(2, p+m+1)-allowance(p)/(d+m)
            if p == 3 and m == 1:
                # Maximum squared centered hook from the variance estimate.
                assert 4*Q(24, 35)**2*12 < (35*cap)**2
                continue
            pair = Q(p+1, p*(d+1))
            value = pair if m == 1 else min(pair, 7*a/18)
            assert value < cap or (value == cap and (p, m) == (4, 1))
    print('small checks', 12)
    for p in range(3, 60):
        d, s = 2*p, p-1
        a = Q(s*(d-s), d*(d-1))
        assert Q(7, 4) <= allowance(p) < 2
        for m in range(1, p+1):
            gap = (d+m)*(Q(2, p+m+1)-7*a/(9*m))-(2-7*a/9)
            assert gap == Q((p-1)*((29*p-25)*m-7*(p+1)**2),
                            9*(d-1)*m*(p+m+1))
    print('identity checks', sum(range(3, 60)))


if __name__ == '__main__':
    assert __debug__
    check()
