"""OpenAI Codex. Exact checks for some signed Cayley numerators."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb
from cayley_positive import mul, numerator
from cayley_valence import valence


def coefficients(poly, pole, through):
    return [sum(a*comb(n-k+pole-1, pole-1)
                for k, a in enumerate(poly) if k <= n)
            for n in range(through+1)]


def check():
    profiles = comparisons = 0
    for pole in range(2, 9):
        p = (pole+1)//2
        through = p+12
        for count in range(pole-1):
            for caps in combinations_with_replacement([Q(0), Q(1,3), Q(2,3), Q(1)], count):
                neg = [Q(1)]
                for c in caps:
                    neg = mul(neg, [1, -c])
                h = coefficients(neg, pole, through)
                for n, (x, y) in enumerate(zip(h, h[1:])):
                    assert (n+2)*x <= (n+1)*y <= (n+pole)*x
                for vals in product(range(3), repeat=4):
                    # Spread the test degree indices across the cutoff.
                    pos = [0]*(2*p+1)
                    for k, a in zip((0, p-1, p, 2*p), vals):
                        pos[k] += a
                    if sum(k*a for k, a in enumerate(pos)) > p*sum(pos):
                        continue
                    full = coefficients(mul(neg, pos), pole, through)
                    for n in range(p, through):
                        assert 0 <= (n+1-p)*full[n+1] <= (n+pole-p)*full[n]
                        w = [((pole-1)*h[n-k]/(n+1-k)) if k <= n
                             else h[0] if k == n+1 else Q(0)
                             for k in range(len(pos))]
                        assert all(a >= b for a, b in zip(w, w[1:]))
                        delta = (n+pole-p)*full[n]-(n+1-p)*full[n+1]
                        assert delta >= sum((p-k)*a*b for k, (a,b) in
                                            enumerate(zip(pos,w))) >= 0
                        comparisons += 1
                    profiles += 1
    for p in range(2, 11):
        for m in range(1, p):
            for beta in [Q(11,10), Q(4,3), Q(2), Q(3), Q(2*p-m,m)]:
                if beta*m > 2*p-m:
                    continue
                # For Q=(X-1)^m (X+beta)^(2p-m), the angular numerator
                # after clearing the two different quadratic factors.
                assert (2*p-m)*beta >= m and (2*p-m)*beta >= m*beta**2
                c = (beta-1)/(beta+1)
                num = [0]*m+[Q(1)]
                for _ in range(2*p-m):
                    num = mul(num, [1,-c])
                b = coefficients(num,2*p,3*p)
                assert all(0 <= b[n] <= b[p]*comb(n+p-1,2*p-1)
                           for n in range(p+1,3*p+1))
    mixed = 0
    roots_grid = [-Q(2), -Q(3,2), -Q(1), -Q(1,2), Q(1,2), Q(1)]
    for p in range(2, 5):
        for roots in combinations_with_replacement(roots_grid, 2*p):
            pos = numerator([r for r in roots if r >= -1])
            if sum(k*a for k,a in enumerate(pos)) > p*sum(pos):
                continue
            poly = numerator(roots)
            if min(poly) >= 0 or valence(roots) != p:
                continue
            b = coefficients(poly, 2*p, 3*p)
            assert all(0 <= b[n] <= b[p]*comb(n+p-1,2*p-1)
                       for n in range(p+1,3*p+1))
            mixed += 1
    print(profiles, comparisons, mixed)


if __name__ == '__main__':
    check()
