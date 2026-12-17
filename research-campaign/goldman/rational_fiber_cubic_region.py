"""Exact quadratic-disk exclusions from the p=2 Schur-Cohn block."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt

from mobius_complex_quartic import scale
from polynomial_grid import add, mul
from rational_fiber_cubic import actual_block, det3, formula_block, negative_definite, polynomial
from rational_fiber_inertia import conjugate, negative_inertia


def norm2(z):
    return z[0]**2 + z[1]**2


def real_part(z):
    return z[0]


def sub(a, b):
    return add(a, scale(b, -1))


def disk_data(u, v, x, y, lam):
    """Return A, Delta, K, L, C for det B(w)=K|w|^2+2 Re(Lw)+C."""
    sigma = norm2(lam)
    U, V, X, Y = norm2(u), norm2(v), norm2(x), norm2(y)
    A = sigma-Y
    d = U+sigma-X-Y
    b = sub(scale(mul(lam, conjugate(u)), -1), mul(conjugate(y), x))
    c0 = scale(mul(lam, conjugate(v)), -1)
    e0 = sub(sub(mul(u, conjugate(v)), mul(lam, conjugate(u))),
             mul(conjugate(y), x))
    Delta = A*d-norm2(b)
    K = -sigma*A
    L = add(
        add(scale(mul(conjugate(e0), conjugate(x)), A),
            scale(mul(conjugate(c0), conjugate(y)), d)),
        add(scale(conjugate(mul(mul(b, e0), y)), -1),
            scale(mul(mul(b, conjugate(x)), conjugate(c0)), -1)))
    f0 = U+V+sigma-X-Y
    C = (Delta*f0-A*norm2(e0)-d*norm2(c0)
         + 2*real_part(mul(mul(b, e0), conjugate(c0))))
    return A, Delta, K, L, C


def expanded_determinant(data, w):
    _, _, K, L, C = data
    return K*norm2(w) + 2*real_part(mul(L, w)) + C


def forbidden_disk(data):
    A, Delta, K, L, C = data
    if A >= 0 or Delta <= 0 or K <= 0:
        return None
    radius2 = (norm2(L)-K*C)/(K*K)
    if radius2 <= 0:
        return None
    center = scale(conjugate(L), -1/K)
    return center, radius2


def check_general_identity():
    vals = (Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1))
    gauss = tuple((r, i) for r, i in product(vals, vals))
    cases = 0
    for k in range(600):
        u, v, x, w, y, lam = tuple(
            gauss[((2*j+1)*k+7*j) % len(gauss)] for j in range(6))
        n = 5 if k % 2 == 0 else 7
        middle = tuple(gauss[(5*k+3*j) % len(gauss)] for j in range(n-5))
        coeffs = polynomial(n, (u, v, x, w, y), middle)
        B = formula_block(coeffs, lam)
        assert B == actual_block(coeffs, lam)
        data = disk_data(u, v, x, y, lam)
        assert det3(B) == expanded_determinant(data, w)
        A, Delta, K, _, _ = data
        assert K == -norm2(lam)*A
        if A < 0 and Delta > 0:
            disk = forbidden_disk(data)
            if disk is not None:
                assert disk[1] > 0
        cases += 1
    return cases


def check_exact_disk_example():
    u, v, x, y = ((Q(2), Q(0)), (Q(1), Q(0)),
                  (Q(1), Q(0)), (Q(2), Q(0)))
    lam = (Q(-1, 4), Q(0))
    data = disk_data(u, v, x, y, lam)
    A, Delta, K, _, _ = data
    assert A == Q(-63, 16)
    assert Delta == Q(369, 256)
    assert K == Q(63, 256)
    center, radius2 = forbidden_disk(data)
    assert center == (Q(16, 7), Q(0))
    assert radius2 == Q(1681, 784) == Q(41, 28)**2

    def check_w(w):
        coeffs = polynomial(5, (u, v, x, w, y))
        B = formula_block(coeffs, lam)
        assert B == actual_block(coeffs, lam)
        assert det3(B) == expanded_determinant(data, w)
        distance2 = norm2(sub(w, center))
        assert (det3(B) < 0) == (distance2 < radius2)
        return B

    inside = ((Q(1), Q(0)), (Q(2), Q(1, 2)))
    outside = ((Q(0), Q(0)), (Q(4), Q(0)), (Q(1), Q(1)))
    checked = 0
    for w in inside:
        B = check_w(w)
        assert negative_definite(B)
        assert negative_inertia(B) == 3
        checked += 1
    for w in outside:
        B = check_w(w)
        assert not negative_definite(B)
        checked += 1
    return checked


def check_nonsymmetric_witness():
    u, v, x, y = ((Q(-3), Q(0)), (Q(-2), Q(0)),
                  (Q(-1), Q(0)), (Q(3), Q(0)))
    lam = (Q(-3, 4), Q(-1, 4))
    data = disk_data(u, v, x, y, lam)
    A, Delta, K, L, C = data
    assert (A, Delta, K, L, C) == (
        Q(-67, 8), Q(129, 64), Q(335, 64),
        (Q(1407, 32), Q(-309, 32)), Q(197973, 512))
    center, radius2 = forbidden_disk(data)
    assert center == (Q(-42, 5), Q(-618, 335))
    assert radius2 == Q(16641, 179560)
    lambda_zero = formula_block(polynomial(5, (u, v, x, center, y)), (Q(0), Q(0)))
    assert lambda_zero == actual_block(polynomial(5, (u, v, x, center, y)), (Q(0), Q(0)))
    assert negative_inertia(lambda_zero) == 2
    assert not negative_definite(lambda_zero)

    def check_w(w, should_be_forbidden):
        coeffs = polynomial(5, (u, v, x, w, y))
        B = formula_block(coeffs, lam)
        assert B == actual_block(coeffs, lam)
        assert det3(B) == expanded_determinant(data, w)
        assert (det3(B) < 0) == should_be_forbidden
        assert negative_definite(B) == should_be_forbidden
        if should_be_forbidden:
            assert negative_inertia(B) == 3

    check_w(center, True)
    check_w((center[0]+Q(1, 100), center[1]-Q(1, 200)), True)
    check_w((Q(0), Q(0)), False)
    return 3


def check_gaussian_target_grid():
    u, v, x, y = ((Q(-1), Q(0)), (Q(-1, 2), Q(1)),
                  (Q(1, 2), Q(-1, 2)), (Q(1), Q(1, 2)))
    targets = ((Q(-1, 4), Q(-1, 2)), (Q(-1, 4), Q(-1, 4)),
               (Q(1, 4), Q(-3, 4)), (Q(1, 4), Q(-1, 2)))
    expected = (
        ((Q(8, 3), Q(-1, 3)), Q(5, 144)),
        ((Q(77, 18), Q(-37, 18)), Q(169, 648)),
        ((Q(3, 2), Q(1, 2)), Q(1, 40)),
        ((Q(164, 75), Q(97, 75)), Q(7921, 18000)),
    )
    radius_upper = (Q(1, 5), Q(13, 25), Q(1, 6), Q(2, 3))
    disks = []
    for lam, (expected_center, expected_radius2) in zip(targets, expected):
        data = disk_data(u, v, x, y, lam)
        assert data[0] < 0 and data[1] > 0
        center, radius2 = forbidden_disk(data)
        assert (center, radius2) == (expected_center, expected_radius2)
        assert radius2 < radius_upper[len(disks)]**2
        disks.append((center, radius2))

        center_poly = polynomial(5, (u, v, x, center, y))
        center_block = formula_block(center_poly, lam)
        assert center_block == actual_block(center_poly, lam)
        assert negative_definite(center_block)
        assert negative_inertia(center_block) == 3

        zero_poly = polynomial(5, (u, v, x, (Q(0), Q(0)), y))
        zero_block = formula_block(zero_poly, lam)
        assert zero_block == actual_block(zero_poly, lam)
        assert norm2(center) > radius2
        assert not negative_definite(zero_block)

    for i in range(4):
        for j in range(i+1, 4):
            ci, _ = disks[i]
            cj, _ = disks[j]
            distance2 = norm2(sub(ci, cj))
            assert distance2 > (radius_upper[i]+radius_upper[j])**2
    return len(disks)


def rational_sqrt_lower(value, denominator=1000):
    return Q(isqrt(value.numerator*denominator**2//value.denominator), denominator)


def check_rational_ray_grid():
    u, v, x, y = ((Q(-1), Q(0)), (Q(-1, 2), Q(1)),
                  (Q(1, 2), Q(-1, 2)), (Q(1), Q(1, 2)))
    parameters = (Q(1, 4), Q(9, 32), Q(5, 16), Q(11, 32), Q(3, 8))
    expected = (
        ((Q(164, 75), Q(97, 75)), Q(7921, 18000)),
        ((Q(25408, 13125), Q(42152, 39375)), Q(78252789169, 317520000000)),
        ((Q(1696, 975), Q(868, 975)), Q(5555449, 48672000)),
        ((Q(58816, 37125), Q(2488, 3375)), Q(9353404369, 282268800000)),
        ((Q(256, 175), Q(314, 525)), Q(1681, 3528000)),
    )
    disks = []
    for t, (expected_center, expected_radius2) in zip(parameters, expected):
        lam = (t, -2*t)
        data = disk_data(u, v, x, y, lam)
        assert data[0] < 0 and data[1] > 0
        center, radius2 = forbidden_disk(data)
        assert (center, radius2) == (expected_center, expected_radius2)
        disks.append((center, radius2))

        coeffs = polynomial(5, (u, v, x, center, y))
        B = formula_block(coeffs, lam)
        assert B == actual_block(coeffs, lam)
        assert negative_definite(B) and negative_inertia(B) == 3

        zero_coeffs = polynomial(5, (u, v, x, (Q(0), Q(0)), y))
        zero_B = formula_block(zero_coeffs, lam)
        assert zero_B == actual_block(zero_coeffs, lam)
        assert norm2(center) > radius2 and not negative_definite(zero_B)

    lower_radii = tuple(rational_sqrt_lower(r2) for _, r2 in disks)
    for i in range(len(disks)-1):
        c0, _ = disks[i]
        c1, _ = disks[i+1]
        assert norm2(sub(c0, c1)) < (lower_radii[i]+lower_radii[i+1])**2
    return len(disks)


if __name__ == "__main__":
    print("General quadratic determinant checks:", check_general_identity())
    print("Exact forbidden-disk checks:", check_exact_disk_example())
    print("Nonsymmetric disk witness checks:", check_nonsymmetric_witness())
    print("Gaussian target-grid disks:", check_gaussian_target_grid())
    print("Rational-ray disk chain:", check_rational_ray_grid())
