"""OpenAI Codex. Exact nonnegative polynomial certificate for the numerator tail."""


def const(n):
    return Polynomial({(0, 0, 0): n})


class Polynomial(dict):
    def __add__(self, other):
        if type(other) == int:
            other = const(other)
        out = Polynomial(self)
        for index, coeff in other.items():
            out[index] = out.get(index, 0) + coeff
        return out

    __radd__ = __add__

    def __mul__(self, other):
        if type(other) == int:
            other = const(other)
        out = Polynomial()
        for a, v in self.items():
            for b, w in other.items():
                i = tuple(x+y for x, y in zip(a, b, strict=True))
                out[i] = out.get(i, 0) + v*w
        return out

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)


X = Polynomial({(1, 0, 0): 1})
Y = Polynomial({(0, 1, 0): 1})
Z = Polynomial({(0, 0, 1): 1})


def positive(gap):
    assert min(gap.values()) >= 0 and gap[(0, 0, 0)] > 0
    return sum(v > 0 for v in gap.values())


def certificate(s, k, m, small, strong=False):
    p = s+k
    d = 2*p
    if small:
        n, t, ell = d-s, p*(d+1), 2
    else:
        n, t, ell = s*(d-s), p*(d-1)*(m+1), m+1
    gap = (p*(d+m)*(2*k*(m+p-1)*ell*t-(k-1)*t*(d+m-s)-n*(m+p-1)*ell*(d+m-s))
           -k*(m+s)*(p+1)*(d+m-s)*ell*t)
    if strong:
        gap = ((d+m)*(2*k*(m+p-1)*ell*t-(k-1)*t*(d+m-s)-n*(m+p-1)*ell*(d+m-s))
               -(k+1)*(m+s)*(d+m-s)*ell*t)
    return positive(gap)


def check():
    blocks = []
    for k in (const(1), Z+2):
        blocks.append(certificate(X+2+Y, k, X+1, True))
    blocks.append(certificate(X+1, Z+2, X+1+Y, False))
    blocks.append(certificate(X+3, const(1), X+3+Y, False))
    # k=1, s=1,2, m>=2. Use the AM-GM estimate.
    for s in (1, 2):
        p, d, m = s+1, 2*(s+1), X+2
        n, t = s*(d-s), d*(d-1)*m
        blocks.append(positive(p*(d+m)*(2*t-n*(d+m-s))-(p+1)*(d+m-s)*t))
    assert blocks == [21, 77, 136, 30, 3, 3]
    sharper = [certificate(X+2+Y, Z+2, X+1, True, True),
               certificate(X+1, Z+2, X+1+Y, False, True)]
    assert sharper == [50, 101]
    print('strong polynomials', len(sharper), 'positive coefficients', sum(sharper))
    print('polynomials', len(blocks), 'positive coefficients', sum(blocks))


def direct():
    from fractions import Fraction as Q
    from math import comb
    from rational_denominator_range import weights
    count = 0
    for p in range(1, 21):
        d = 2*p
        for m in (*range(1, p+1), p+1, d, d*d):
            lam = Q(m*(p+1), d*(m+p-1))
            assert Q(m, d+m-1) < lam*Q(d, p+1)
            for k in range(1, p+1):
                s = p-k
                f = Q(m*(d+m), d*(m+s))
                r = Q(k-1, m+p-1)
                mu = Q(m*(d-s), d*(m+s))
                assert mu == lam+f*r
                t = comb(d, s)*comb(d+m-1, m)
                transfer, goodman = weights(p, d, k, p+m)
                assert transfer == mu*t
                assert goodman == t*f*Q(2*k, d+m-s)
                count += 1
                if k == p:
                    assert goodman == t
                    continue
                q = Q(d-s, p*(d+1)) if m < s else Q(s*(d-s), p*(d-1)*(m+1))
                ell = 2 if m < s else m+1
                cost = max(r, q+r/ell)
                if k == 1 and s <= 2 and m >= 2:
                    cost = Q(s*(d-s), d*(d-1)*m)
                gain = (Q(goodman, t)-cost*f)/lam
                if k == s == m == 1:
                    assert goodman == 5 and (goodman-2)/(t*lam) == Q(1, 2)
                else:
                    assert gain > (Q(1, p) if k == 1 else Q(k+1, p+1))
    print('weight comparisons', count)


if __name__ == '__main__':
    assert __debug__
    check()
    direct()
