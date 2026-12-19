"""OpenAI Codex. Degree coverage with a complex derivative perturbation."""
from fractions import Fraction as Q
from hook_tail import X, positive
from hook_valent import rising
from math import comb


def step(p, k, j):
    n, s, b = 2*(p+k), p-k, p+3*k
    return positive(5**j*9**(3-j)*rising(n, 6+2*j)
                    -8**j*40**(3-j)*rising(s, 3-j)*rising(b, 3+3*j))


def check():
    r, eps = Q(3, 5), Q(1, 8)
    assert Q(9, 40)*(1+Q(9, 2)*eps) < Q(1, 4)+15*eps/16
    assert (1+r)**2/(1-eps*(1+r)**2) == Q(64, 17)
    assert r*r/(4*(1-r*r)) == Q(3, 8)**2
    assert Q(64, 17)*eps/8*Q(3, 8) == Q(3, 136)
    assert Q(25, 16)/(1-Q(3, 136)) == Q(425, 266) < Q(8, 5)
    blocks = []
    for p in (16, 17, 18):
        for j, k in enumerate(((p+2)//3, 2*p//3), 1):
            assert comb(2*(p+k), p-k)*Q(5, 8)**k*Q(9, 40)**(p-k) > 16
            blocks.append(step(p+3*X, k+j*X, j))
    assert blocks == [9, 11]*3
    print('steps', blocks)
    count = 0
    for p in range(10, 16):
        for k in range((p+2)//3, 2*p//3+1):
            total = sum((i+1)*comb(2*p, p-i)*comb(i+k-1, i-k)
                        for i in range(k, p))
            assert total > 2*p*Q(8, 5)**k*(Q(40, 9)**(p-k)+4**(p-k))
            count += 1
    print('small degrees', count)
    ratios = 0
    for p in range(10, 75):
        for i in range((p+2)//3, p-1):
            assert (i+2)*comb(2*p, p-i-1) <= r*(i+1)*comb(2*p, p-i)
            ratios += 1
    print('convolution ratios', ratios)


if __name__ == '__main__':
    assert __debug__
    check()
