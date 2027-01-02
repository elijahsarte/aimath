"""OpenAI Codex. Opposite-phase coefficient and zero-location checks."""

from fractions import Fraction as Q
from math import comb, factorial

from cayley_positive import mul
from cayley_valence import eval_poly, sturm, variation
from mobius_polygon import cleared_count, coeff
from mobius_small_valence import powers


def jacobi_in_t(m, n):
    out = [Q(0)] * n
    for j, term in enumerate(powers([Q(-1), Q(1)], n - 1)):
        factor = comb(n, j + 1) * comb(m - 1, j)
        for k, entry in enumerate(term, start=n - 1 - j):
            out[k] += factor * entry
    return out


def check_roots():
    checked = 0
    for p in range(2, 17):
        for m in (2 * p - 1, 2 * p):
            poly = jacobi_in_t(m, p)
            seq = sturm(poly)
            assert len(seq[-1]) == 1
            assert eval_poly(poly, Q(0)) and eval_poly(poly, Q(1))
            assert variation(seq, Q(0)) - variation(seq, Q(1)) == p - 1
            weighted = mul([Q(0)] * (m - p) + [Q(1), Q(-1)], poly)
            primitive = [Q(0)] * (m - 1) + powers([Q(1), Q(-1)], p)[-1]
            derivative = [Q((-1)**(p - 1) * comb(k, p - 1)) * primitive[k]
                          for k in range(p - 1, len(primitive))]
            assert derivative == weighted
            for order in range(p - 1):
                assert not sum(value / (order + k + 1) for k, value in enumerate(weighted))
            checked += 1
    assert coeff(3, 2, Q(-1), Q(1, 2)) == 0
    assert coeff(3, 3, Q(-1), Q(1, 2)) == Q(1, 4)
    assert cleared_count(3, Q(-1), Q(1, 2), Q(-1, 27), 1) == 2
    return checked


def check_weights():
    count = 0
    for p in range(1, 33):
        for n in range(p + 1, p + 16):
            bound = Q(2, n + 1) * comb(n + p, p + 1) * comb(n - 2, p - 1)
            assert bound == Q(2 * factorial(n + p), (n * n - 1) * factorial(p + 1)
                              * factorial(p - 1) * factorial(n - p - 1))
            for m in range(2, 2 * p + 1):
                M = max(m, n)
                assert all(comb(M, l) <= M * bound for l in range(1, min(m, n) + 1))
                count += 1
    return count


def check_coefficients():
    count = 0
    for p in range(1, 9):
        for m in range(2, 2 * p + 1):
            for n in range(p + 1, p + 8):
                M = max(m, n)
                ratio_bound = max(Q(comb(M, l), M) for l in range(1, min(m, n) + 1))
                for a in (Q(1, 3), Q(2, 3), Q(1)):
                    for t in (Q(0), Q(1, 8), Q(1, 2), Q(3, 4), Q(1)):
                        b = a * t
                        assert abs(coeff(m, n, -a, b)) <= (
                            m * (a - b) * a**(n - 1) * ratio_bound)
                        count += 1
    return count


if __name__ == "__main__":
    print(f"Verified {check_roots()} exact Rodrigues and Sturm profiles")
    print(f"Verified {check_weights()} binomial weight comparisons")
    print(f"Verified {check_coefficients()} rational coefficient inequalities")
