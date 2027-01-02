"""Exact squared volume bounds for two distinct large pairs."""
from fractions import Fraction as F
from math import isqrt
from pair import N, RECORD

def bounds():
    for g,h in [(-13,15),(15,15)]:
        loss = F(2,N+g)
        area = (N*N-g*g)*(N*N-h*h)
        yield (g,h,'disjoint'), area*(N-loss)**19
        yield (g,h,'overlap'), F(area,N)*(N-loss)**20
    for c in range(6):
        loss = F(2,5+c)
        yield (-13,-13,'disjoint',c), 360**2*(1-F(c*c,25))*(N-loss)**19
        z = 3+4*c
        gram = N**3-N*(2*169+z*z)+2*169*z
        yield (-13,-13,'overlap',c), gram*(N-loss)**20

if __name__ == '__main__':
    table = dict(bounds())
    assert len(table) == 16
    assert all(0 <= square < RECORD**2 for square in table.values())
    worst = max(table,key=table.get)
    cap = table[worst]
    print(worst,isqrt(cap.numerator//cap.denominator)//(2**22))
