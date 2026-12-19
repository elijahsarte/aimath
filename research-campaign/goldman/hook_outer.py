"""OpenAI Codex. Exact checks for a factored outer polynomial."""
from fractions import Fraction as Q
from hook_tail import X, positive
from hook_valent import rising
from math import comb


def step(p, k, j):
    n, s, b = 2*(p+k), p-k, p+3*k
    return positive(5**j*27**(3-j)*rising(n, 6+2*j)
                    -8**j*160**(3-j)*rising(s, 3-j)*rising(b, 3+3*j))


def check():
    r, eps = Q(3, 5), Q(1, 8)
    assert r/(1-r)**2+eps*r+eps*r/8*Q(3, 8) < 4
    assert 1+Q(47, 128*16) < Q(47, 45)
    assert 4*(1+Q(25, 16*4*16)) < Q(40, 9)
    blocks = []
    for p in (31, 32, 33):
        for j, k in enumerate(((p+2)//3, 2*p//3), 1):
            assert comb(2*(p+k), p-k)*Q(5, 8)**k*Q(27, 160)**(p-k) > 16
            blocks.append(step(p+3*X, k+j*X, j))
    assert blocks == [9, 11]*3
    print('steps', blocks)
    count = 0
    for p in range(10, 31):
        c = 16 if p >= 16 else 20 if p >= 13 else 32
        for k in range((p+2)//3, 2*p//3+1):
            s = p-k
            total = sum((i+1)*comb(2*p, p-i)*comb(i+k-1, i-k)
                        for i in range(k, p))
            assert (1-Q(4, c))**(s-1)*total > 2*p*Q(8, 5)**k*(
                    Q(40, 9)**s+4**s*(1+Q(25, 64*c))**(s-1))
            count += 1
    print('direct degrees', count)


if __name__ == '__main__':
    assert __debug__
    check()
