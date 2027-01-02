"""OpenAI Codex. Exact constants for the holomorphic disk inverse construction."""
from fractions import Fraction as Q
from itertools import product
from section_derivative_disk import WITNESS, OFFSET, s


def radial_cap(r):
    assert 0 <= r < 1
    return sum(r**(2*j+1)/(2*j+1) for j in range(6)) + r**13/(13*(1-r*r))


def audit():
    assert __debug__
    L, _ = WITNESS
    d = s.A0[1]
    assert s.A0[0] == s.C0[0] == 0 and 0 < d and 0 < s.S < 1-d
    assert s.S == Q('.59') and L == Q('.448602291402')
    shifted = radial_cap(d) + abs(s.C0[1]-OFFSET)
    centered = radial_cap(s.S) - L
    assert shifted < Q('.236') and centered < Q('.230')
    assert L + 2*max(shifted, centered) < Q('.921')
    # Check the real-discriminant identity on rational boxes. The proof
    # for arbitrary parameters is the square decomposition in inverse_disk.md.
    count = 0
    for a,real,u,v in product((Q(k,20) for k in range(6)),
                               (L,Q('.5'),Q(1),Q(2)),
                               (Q(k,20) for k in range(-8,9)),
                               (Q(k,20) for k in range(-8,9))):
        if u*u+v*v >= L*L:
            continue
        imag = 2*a*v/real
        disc = real**2-imag**2 + 4*a*(a-u)
        assert 0 < disc == (real-2*a*u/real)**2+4*a*a*(1-(u*u+v*v)/real**2)
        count += 1
    print('discriminants',count,'center, shifted, contraction denominator bounds',
          *(Q(-(-x*10**8//1),10**8) for x in (centered,shifted,L+2*max(shifted,centered))))


if __name__ == '__main__':
    audit()
