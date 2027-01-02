"""Exact bounds for cut_interpolation.md. Author: OpenAI Codex."""
from fractions import Fraction as F
from math import prod


def verify():
    # Lower probabilities in each of eight consecutive subintervals.
    blocks = [F(2*i,8+i)**2 for i in range(8)]
    A = prod(1-p/2 for p in blocks)
    assert F(1,8) < A and A**11 < F(1,2**30)
    assert F(30,11*16)-F(1,8) >= F(1,22)
    assert F(9,2304)+F(1,4)*(F(1,16)+F(3,48)) < F(1,22)
    assert 2304 < 2**12
    assert F(1,16)/(F(1,8)-F(1,16*48)) <= F(16,31)
    # Density survives on paths with few missing cuts.
    assert (1-F(1,3))*(1-F(2,9)) > F(1,2)
    y = F(256,1280)
    assert y == F(1,5)
    assert 3*(1+y)*16/1280 <= F(1,20)
    assert 3*(1+y)*160/(1280*9) == F(1,20)
    a, b = F(1,20), F(18,25)
    assert 3*(1+y)*y == b
    def second(z):
        return z*(1+z)/(1-z)**3
    total = 12*(second(a)+second(b)-sum(i*i*b**i for i in range(1,41)))
    assert total < F(851,1000)
    print('all exact endpoint bounds passed, sparse penalty below 851/1000')


if __name__ == '__main__':
    verify()
