"""OpenAI Codex. Gaussian-rational coefficient and winding replay."""

from fractions import Fraction as Q
from math import comb

from mobius_polygon import coeff
from polynomial_grid import add, mul
from polynomial_winding import root_count


def scale(z, real):
    return z[0] * real, z[1] * real


def powers(z, n):
    out = [(Q(1), Q(0))]
    for _ in range(n):
        out.append(mul(out[-1], z))
    return out


def norm_square(z):
    return z[0] * z[0] + z[1] * z[1]


def norm_sum_bound(value, first, second):
    excess = norm_square(value) - norm_square(first) - norm_square(second)
    return excess <= 0 or excess * excess <= 4 * norm_square(first) * norm_square(second)


def coefficient(m, n, a, b):
    aa = powers(a, min(m, n))
    bb = powers(b, n)
    value = (Q(0), Q(0))
    for k in range(min(m, n) + 1):
        value = add(value, scale(mul(aa[k], bb[n - k]),
                                 comb(m, k) * comb(n - k + m - 1, m - 1)))
    return value


def check_coefficients():
    nodes = [(Q(i, 3), Q(j, 3)) for i, j in ((0, 0), (0, 3), (3, 0), (2, 2),
                                             (-3, 0), (1, -2), (-2, -1), (0, -3))]
    cnt = 0
    for m in (2, 3, 4):
        for a in nodes:
            for b in nodes:
                first = coefficient(m, 1, a, b)
                second = coefficient(m, 2, a, b)
                for n in range(3, 19):
                    w1, w2 = Q(n * (n * n - 4), 3), Q(n * (n * n - 1), 6)
                    assert norm_sum_bound(coefficient(m, n, a, b), scale(first, w1), scale(second, w2))
                    h = n - 3
                    at_zero = (1 + (n - 1) + Q(4, 9) * comb(n - 1, 2)
                               + Q(2, 27) * comb(n - 1, 3))
                    assert 81 * (w1 - at_zero) == 26*h**3 + 222*h*h + 484*h + 126
                    cnt += 1
    return cnt


def check_three_rows_all_degrees():
    w = Q(44, 7)
    assert w*w/8 + w**3/24 < 16
    assert w*w/4 + w**3/16 + w**4/120 < 39
    assert 1 + 2*w + w*w + w**3/6 + w**4/120 < 110
    for s in (Q(1), Q(15, 4)):
        assert s**3 + s*s + s + 39 < 35 + 20*s
    count = 0
    for m in range(5, 46):
        x = Q(314159, 50000 * m)
        lower_sine = x - x**3 / 6
        for d in (Q(0), Q(1, 3), Q(2, 3), Q(5, 6)):
            b = (d, Q(0))
            for i, j in ((1, 2), (3, 1), (4, 0), (-2, 2), (-4, 0), (2, 4), (6, 0)):
                c = (Q(i, m), Q(j, m))
                a = add(c, scale(b, -1))
                center_num = add((Q(1), Q(0)), mul(a, b))
                if norm_square(a) > 1 or norm_square(c) > lower_sine**2 * norm_square(center_num):
                    continue
                first, second, third, fourth, fifth = (coefficient(m, n, a, b) for n in (1, 2, 3, 4, 5))
                correction = scale(mul(c, c), Q(m*m - 1, 12))
                assert mul(first, third) == add(mul(second, second), scale(mul(mul(first, first), correction), -1))
                assert norm_sum_bound(third, scale(first, 5), scale(second, 4))
                e = scale(c, m - 1)
                e2 = mul(e, e)
                b2 = mul(b, b)
                leading = mul(second, add(scale(mul(b, second), 2), scale(mul(first, b2), -1)))
                residual = add(scale(mul(b, e2), -Q(1, 2 * (m - 1))),
                               scale(mul(e2, e), Q((m - 2) * (m - 3), 24 * (m - 1)**2)))
                assert mul(first, fourth) == add(leading, mul(mul(first, first), residual))
                assert norm_sum_bound(fourth, scale(first, 16), scale(second, 10))
                kappa = Q((m - 2) * (m - 3), 24 * (m - 1)**2)
                nu = Q((m - 2) * (m - 3) * (m - 4), 120 * (m - 1)**3)
                f2 = mul(first, first)
                e3, e4 = mul(e2, e), mul(e2, e2)
                inner = add(add(mul(second, second), mul(b, mul(first, second))), scale(mul(b2, f2), -1))
                leading_fifth = mul(mul(second, b), inner)
                residual_fifth = add(add(scale(mul(b2, e2), -Q(1, m - 1)),
                                         scale(mul(b, e3), 4 * kappa - Q(1, 8))), scale(e4, nu))
                assert mul(f2, fifth) == add(leading_fifth, mul(mul(first, f2), residual_fifth))
                assert norm_sum_bound(fifth, scale(first, 35), scale(second, 20))
                count += 1
    return count


def check_geometry():
    count = 0
    for a in ((Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(-2, 3), Q(1, 3))):
        for b in ((Q(1, 2), Q(0)), (Q(-1, 3), Q(1, 2)), (Q(0), Q(0))):
            one = (Q(1), Q(0))
            center = scale(add(one, mul(a, (b[0], -b[1]))), 1 / (1 - norm_square(b)))
            radius_square = norm_square(add(a, b)) / (1 - norm_square(b))**2
            for v in (one, (Q(3, 4), Q(4, 5)), (Q(-2, 5), Q(1, 3))):
                left = norm_square(add(v, scale(one, -1))) - norm_square(add(a, mul(b, v)))
                right = norm_square(add(v, scale(center, -1))) - radius_square
                assert left == (1 - norm_square(b)) * right
                count += 1

    a, b, center = (Q(0), Q(1)), (Q(1, 2), Q(0)), (Q(4, 3), Q(2, 3))
    for m in (3, 4):
        value = scale(powers(scale(center, Q(1, 2)), m)[m], -1)
        aa, bb = powers(a, m), powers(scale(b, -1), m)
        fiber = [scale(add(aa[k], scale(mul(value, bb[k]), -1)), comb(m, k))
                 for k in range(m + 1)]
        assert root_count(fiber) == 2
    # The regular 20-gon has two consecutive vertices at radii about cos(pi/20).
    W = -Q(79, 80)**20
    a_real = -Q(3, 10)
    fiber = [(Q(1) - W, 0)] + [(comb(20, k) * a_real**k, 0) for k in range(1, 21)]
    assert root_count(fiber) == 2
    assert coeff(20, 3, a_real, Q(0)) / coeff(20, 1, a_real, Q(0)) == Q(513, 100)
    return count


if __name__ == "__main__":
    print(f"Verified {check_coefficients()} exact complex coefficient inequalities")
    print(f"Verified {check_geometry()} rational disk-image identities and three fiber witnesses")
    print(f"Verified cubic through quintic rows for {check_three_rows_all_degrees()} profiles beyond degree four")
