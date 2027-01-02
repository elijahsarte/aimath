"""OpenAI Codex. Exact sharp column and tail budget checks."""
from fractions import Fraction as Q
from hook_tail import X, Y, const, positive


def gap(p, m, small):
    d = 2*p
    pay = 2*(p-1)*p*(d+1) if small else 2*d*(d-1)*m
    return positive(pay-((p+2)*d-(3*p-1)*m)*(p+m+1))


def check():
    blocks = [gap(2*(X+2)+Y+1, X+2, True), gap(X+5, 1, True),
              gap(2*(X+2), X+2+Y, False), gap(2*(X+2)+1, X+3+Y, False),
              gap(const(2), X+2, False), gap(const(3), X+2, False)]
    assert blocks == [10, 4, 9, 9, 3, 3]
    print('polynomials', len(blocks), 'positive coefficients', sum(blocks))
    for p in (2, 3, 4):
        d = 2*p
        a = Q((p-1)*(p+1), d*(d-1))
        b = a*d/(d+1)
        target = Q(2, p+2)
        assert min(b, Q(p+1, p*(d+1)))+Q(1, d+1) < target
        assert b + 1/(b*(d+1)**2) < target
    direct = ratios = 0
    for p in range(2, 22):
        d = 2*p
        a = Q((p-1)*(p+1), d*(d-1))
        for m in (*range(1, p+1), d, 5*p):
            alpha = 1-Q(m+p-1, m*(d-1))
            assert alpha > 0
            c = Q(m+p-1, m)
            for j in range(1, m+1):
                c *= Q(m+1-j, d+m-j)
                assert c <= 1 and 1-c*j/m >= alpha
                ratios += 1
            if m == 1 and p <= 4:
                continue
            cap = Q(p+1, p*(d+1)) if 2*m < p else a/m
            actual = Q(2, d+m)+cap*(1-alpha*m/(a*(d+m)))
            assert actual < Q(2, p+m+1)
            direct += 1
    print('short cases', 3, 'direct bounds', direct, 'tail ratios', ratios)


def counterexamples():
    # Rational finite instances for a relaxation by 1/1000 in a single place.
    count = 0
    eps = Q(1, 1000)
    for p in range(2, 19):
        d = 2*p
        for k in range(2, p+1):
            for column in [k, 1, 0]:
                a1 = Q(2, p+1)+eps*(column == 1)
                ak = Q(k+1, p+1)+eps*(column == k)
                beta = Q(d, p+1)-eps*(column == 0)
                t = Q(1, d)
                v = (1-ak+beta*t)/(1+a1)
                assert 0 < v < 1
                assert 1-v+beta*t == ak+a1*v
                assert 1-v+Q(d, p+1)*t > Q(k+1, p+1)+Q(2, p+1)*v
                assert p-k+d*t > (p+3)*v
                m = 10**10
                def hook(i):
                    return Q(m*(p+i), d*(m+p-i))
                def weight(i):
                    return Q(m*(d+m)*2*i, d*(m+p-i)*(p+m+i))
                lhs = hook(k)-v*hook(1)+t*Q(m, d+m-1)
                assert lhs > weight(k)+v*weight(1)
                count += 1
    print('relaxation witnesses', count)


if __name__ == '__main__':
    assert __debug__
    check()
    counterexamples()
