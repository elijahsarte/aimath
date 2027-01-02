"""Exact Schur complement test for a distinguished pair at order 23."""
from fractions import Fraction
from math import isqrt

RECORD = 2779447296000000
N = 23

def pair_cap(g):
    # Half-sum and half-difference have disjoint supports m and k.
    m, k = (N + g) // 2, (N - g) // 2
    assert m % 2 == 1 and k % 2 == 0 and m + k == N and 0 < k < N
    losses = [Fraction(s*s,m) + Fraction(t*t,k)
              for s in range(-m,m+1,2) for t in range(-k,k+1,2)]
    assert min(losses) == Fraction(1,m)
    square = 4*m*k*(N-min(losses))**(N-2)
    return isqrt(square.numerator//square.denominator)//(2**(N-1))

if __name__ == '__main__':
    caps = {g:pair_cap(g) for g in range(-21,23,4)}
    assert RECORD == 662671875 * 2**22
    assert [g for g,c in caps.items() if c * 2**22 < RECORD] == [-21,-17,19]
    print(caps)
