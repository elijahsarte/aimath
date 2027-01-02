"""OpenAI Codex. Exact binomial root counts and phase monotonicity."""

from fractions import Fraction as Q
from math import comb

from cayley_valence import sturm, variation
from mobius_complex_quartic import coefficient, norm_square, scale
from polynomial_grid import add


def check_roots():
    count = 0
    for m in range(2, 23):
        for n in range(1, 23):
            degree = min(m, n) - 1
            poly = [Q(comb(m, j + 1) * comb(n - 1, j)) for j in range(degree + 1)]
            limit = 2 + max(abs(x / poly[-1]) for x in poly)
            seq = sturm(poly)
            assert len(seq[-1]) == 1
            assert variation(seq, -limit) - variation(seq, Q(0)) == degree
            count += 1
    return count


def check_phases():
    phi = [(-Q(1), Q(0))]
    for parameter in (Q(5), Q(2), Q(1), Q(1, 2), Q(1, 5), Q(0)):
        denominator = 1 + parameter**2
        phi.append(((1 - parameter**2) / denominator, 2 * parameter / denominator))

    count = 0
    for b in (Q(1, 4), Q(1, 2), Q(3, 4), Q(11, 12)):
        for u in (Q(1, 10), Q(1, 4), Q(1, 2), Q(2, 3)):
            a_values = [add(scale(unit, u), (-b, Q(0))) for unit in phi]
            for m in (2, 3, 4, 6, 9, 14):
                for n in (1, 2, 3, 4, 5, 10, 15):
                    magnitudes = [norm_square(coefficient(m, n, a, (b, Q(0)))) for a in a_values]
                    if n == 1:
                        assert all(x == magnitudes[0] for x in magnitudes)
                    else:
                        assert all(x < y for x, y in zip(magnitudes, magnitudes[1:]))
                    count += len(magnitudes) - 1
            for q in (Q(1, 4), Q(1, 2), Q(3, 4), Q(9, 10)):
                lower_unit = (u*u + b*b - 1) / (2*b)
                lower_valence = (u*u/(q*q) - (1 - b*b)**2 - b*b*u*u) / (2*b*(1 - b*b))
                for a in a_values:
                    real = a[0] + b
                    center_num = add((Q(1), Q(0)), scale(a, b))
                    assert (norm_square(a) <= 1) == (real >= lower_unit)
                    assert (u*u <= q*q*norm_square(center_num)) == (real >= lower_valence)
    return count


if __name__ == "__main__":
    print(f"Verified {check_roots()} exact negative-root counts")
    print(f"Verified {check_phases()} rational phase monotonicity comparisons")
