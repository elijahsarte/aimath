"""OpenAI Codex. Exact degree coverage for analytic perturbations of the Koebe map."""
from fractions import Fraction as Q
from math import comb
from hook_tail import X, const, positive


def rising(n, r):
    out = const(1)
    for i in range(1, r+1):
        out = out*(n+i)
    return out


def H(p, k):
    return comb(2*(p+k), p-k)*Q(32, 49)**k*Q(9, 40)**(p-k)


def step(p, k, j):
    n, s, b = 2*(p+k), p-k, p+3*k
    left = 32**j*9**(3-j)*rising(n, 6+2*j)
    right = 49**j*40**(3-j)*rising(s, 3-j)*rising(b, 3+3*j)
    return positive(left-right)


def check():
    assert Q(9, 40)*Q(49, 32) < Q(1, 4)+Q(15, 16*8)
    assert 8*Q(1, 8)*Q(9, 8) <= Q(3, 2)
    assert 1-Q(9, 16) == Q(7, 16) and 3*Q(7, 16) >= Q(9, 8)
    blocks = []
    for p in (13, 14, 15):
        for j, k in enumerate(((p+2)//3, (2*p)//3), 1):
            assert H(p, k) > 16
            blocks.append(step(p+3*X, k+j*X, j))
    print('steps', blocks)
    direct = 0
    for p in range(10, 13):
        for k in range((p+2)//3, 2*p//3+1):
            total = sum((i+1)*comb(2*p, p-i)*comb(i+k-1, i-k)
                        for i in range(k, p))
            assert total > 2*p*Q(49, 32)**k*(Q(40, 9)**(p-k)+4**(p-k))
            direct += 1
    print('small degrees', direct)
    counts = 0
    for p in range(13, 75):
        prev = None
        for k in range((p+2)//3, 2*p//3+1):
            s, n, b = p-k, 2*(p+k), p+3*k
            ratio = Q((n+1)*(n+2)*s, (b+1)*(b+2)*(b+3))*Q(32, 49)*Q(40, 9)
            assert H(p, k) > 16 and H(p, k+1) == ratio*H(p, k)
            assert prev is None or ratio < prev
            prev = ratio
            assert sum(comb(2*p, s-i)*comb(2*k, i) for i in range(s+1)) == comb(n, s)
            assert (p+k)*comb(2*k, s) <= k*comb(n, s)
            counts += 1
    print('ratio and convolution checks', counts)


if __name__ == '__main__':
    assert __debug__
    check()
