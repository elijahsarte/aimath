"""Exact interval arithmetic for nonnegative Galerkin trial coefficients.
Inputs must enclose actual weak residual and stiffness integrals; synthetic
regressions below do not supply Zhang's surface integrals."""
from fractions import Fraction as F
from itertools import product

def energy_certificate(b, M, x):
    n = len(x)
    if n == 0 or len(b) != n or len(M) != n or any(len(row) != n for row in M):
        raise ValueError('invalid dimensions')
    x = list(map(F, x))
    if any(t < 0 for t in x):
        raise ValueError('nonnegative coefficients required; flip basis signs first')
    for lo, hi in [*b, *(q for row in M for q in row)]:
        if F(lo) > F(hi):
            raise ValueError('invalid interval')
    return 2*sum(F(b[i][0])*x[i] for i in range(n))-sum(x[i]*F(M[i][j][1])*x[j] for i in range(n) for j in range(n))

if __name__ == '__main__':
    b=[(3,3),(4,4)]
    M=[[(2,2),(F(-1,2),F(-1,2))],[(F(-1,2),F(-1,2)),(3,3)]]
    x=[F(44,23),F(38,23)]
    gain=energy_certificate(b,M,x)
    assert gain==F(284,23) and gain>F(9,2)+F(16,3)
    print('PASS: coupled two-mode gain =',gain,'(uncoupled sum =',F(9,2)+F(16,3),')')
    e=F(1,1000)
    bi=[(F(a)-e,F(a)+e) for a,_ in b]
    Mi=[[(F(a)-e,F(a)+e) for a,_ in row] for row in M]
    g=energy_certificate(bi,Mi,x)
    for vals in product(*bi,*(q for row in Mi for q in row)):
        exact=2*sum(vals[i]*x[i] for i in range(2))-sum(x[i]*vals[2+i*2+j]*x[j] for i in range(2) for j in range(2))
        assert g<=exact
    print('PASS: certified lower endpoint at all 64 corners =',g)
    for xx in ([-1,1], []):
        try: energy_certificate(b,M,xx)
        except ValueError: pass
        else: raise AssertionError('invalid input accepted')
    print('PASS: invalid trials rejected')
    print('Synthetic test data only; no new global Bloch endpoint.')
