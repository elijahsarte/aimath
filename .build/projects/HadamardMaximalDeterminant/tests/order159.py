"""Third moment sieve at order 23, T=159. All comparisons rational."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, factorial
from moment_loss import penalty
from row_compression import RECORD
from spectral_budget import frontier


def integral(m, count):
    return sum(Q(3*m*m*(2*j+1)**2,
                             36*64*(3*m*(2*j+1)+Q(count, 8)*(3*j*j+3*j+1)))
                           for j in range(8))


def profiles():
    assert frontier(17)[0] == 7
    for a, b, c in product(range(-3, 5), repeat=3):
        p, q, r = map(penalty, (a, b, c))
        if p+q+r <= 6:
            hits = p*bool(b or c)+q*bool(c or a)+r*bool(a or b)
            assert 6*a*b*c <= 2*(a*b+b*c+c*a+hits)+6*(p*q+q*r+r*p)
    x = Q(5083, 10000)
    assert RECORD**2*688*sum(x**j/factorial(j) for j in range(10)) > 24**23*159
    for t in range(7):
        m = 17+2*t
        root = Q(isqrt(2*m*10**8)+1, 10000)
        r = (24+4*root)*159*688/8464
        assert (500-Q(1156, 23))/r > x
        for v in range(56, 500, 2):
            hits = min(21, (v-28)//5+2*t)
            triangles = (v-2*m+2*t*hits+3*t*(t-1))//6
            # Jensen within each of eight equal integration subintervals.
            for count in range(triangles, -1, -1):
                loss = integral(m, count)
                if loss+(v-Q(1156, 23))/r >= x:
                    break
                yield t, v, count


def exceptional():
    """Surviving (entry, V, signed triangles, endpoint degree sum)."""
    root = Q(617, 100)
    assert root**2 > 38
    for t, v, c in profiles():
        if not t:
            continue
        # Negative counts are excluded even without the fourth moment.
        assert c > 0
        base = integral(19, c)+(v-Q(1156, 23))*8464/((24+4*root)*159*688)
        for edge in (-1, 2):
            for u in range(2*edge, isqrt(2*v)+1):
                q, r = divmod(34-u, 21)
                if v < (u*u+1)//2+21*q*q+r*(2*q+1):
                    continue
                excess = 2*u+4 if edge < 0 else u-4
                if 6*c > v-38+excess:
                    continue
                diagonal = v+4*u+8
                correction = Q(diagonal, 5184)/(1+root/6)/(1+Q(c, 38))**2
                if base+correction < Q(5083, 10000):
                    yield edge, v, c, u


if __name__ == "__main__":
    rows = list(profiles())
    assert {t for t, _, _ in rows} == {0, 1}
    for t in (0, 1):
        print(t, max(v for k, v, _ in rows if k == t))
    cases = list(exceptional())
    assert len(cases) == 85 and all(e == -1 and v <= 100 for e, v, _, _ in cases)
    print("single penalty:", len(cases), "profiles, entry -1 only")
