"""Exact quadratic-disk exclusions from the p=2 Schur-Cohn block."""

from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt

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


def poly_trim(values):
    values = list(values)
    while len(values) > 1 and values[-1] == (Q(0), Q(0)):
        values.pop()
    return values


def poly_add(left, right):
    size = max(len(left), len(right))
    values = []
    for i in range(size):
        a = left[i] if i < len(left) else (Q(0), Q(0))
        b = right[i] if i < len(right) else (Q(0), Q(0))
        values.append(add(a, b))
    return poly_trim(values)


def poly_scale(values, scalar):
    return poly_trim([scale(value, scalar) for value in values])


def poly_mul(left, right):
    values = [(Q(0), Q(0)) for _ in range(len(left)+len(right)-1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            values[i+j] = add(values[i+j], mul(a, b))
    return poly_trim(values)


def poly_conjugate(values):
    return poly_trim([conjugate(value) for value in values])


def poly_norm(values):
    result = poly_mul(values, poly_conjugate(values))
    assert all(value[1] == 0 for value in result)
    return result


def poly_real(values):
    assert all(value[1] == 0 for value in values)
    return [value[0] for value in values]


def poly_sub(left, right):
    return poly_add(left, poly_scale(right, -1))


def poly_eval(values, point):
    result = (Q(0), Q(0))
    for value in reversed(values):
        result = add(mul(result, (point, Q(0))), value)
    return result


def poly_derivative(values):
    if len(values) == 1:
        return [(Q(0), Q(0))]
    return poly_trim([scale(values[i], i) for i in range(1, len(values))])


def affine_power_coefficients(values, left, right):
    result = [(Q(0), Q(0))]
    power = [(Q(1), Q(0))]
    affine = [(left, Q(0)), (right-left, Q(0))]
    for coefficient in values:
        result = poly_add(result, poly_mul(power, [coefficient]))
        power = poly_mul(power, affine)
    return poly_trim(result)


def bernstein_coefficients(values, left, right):
    power = poly_real(affine_power_coefficients(values, left, right))
    degree = len(power)-1
    return [sum(power[j]*Q(comb(k, j), comb(degree, j))
                for j in range(k+1)) for k in range(degree+1)]


def abs_polynomial_bound(values, endpoint):
    return sum(abs(value[0])*endpoint**i for i, value in enumerate(values))


def symbolic_fixed_ray():
    zero = (Q(0), Q(0))
    one = (Q(1), Q(0))
    u, v, x, y = ((Q(-1), Q(0)), (Q(-1, 2), Q(1)),
                  (Q(1, 2), Q(-1, 2)), (Q(1), Q(1, 2)))
    lam = [zero, (Q(1), Q(-2))]
    sigma = poly_norm(lam)
    U, V, X, Y = (poly_norm([u]), poly_norm([v]),
                  poly_norm([x]), poly_norm([y]))
    A = poly_sub(sigma, Y)
    d = poly_sub(poly_sub(poly_add(U, sigma), X), Y)
    b = poly_sub(poly_scale(poly_mul(lam, poly_conjugate([u])), -1),
                 poly_mul(poly_conjugate([y]), [x]))
    c0 = poly_scale(poly_mul(lam, poly_conjugate([v])), -1)
    e0 = poly_sub(poly_sub(poly_mul([u], poly_conjugate([v])),
                           poly_mul(lam, poly_conjugate([u]))),
                  poly_mul(poly_conjugate([y]), [x]))
    Delta = poly_sub(poly_mul(A, d), poly_norm(b))
    K = poly_scale(poly_mul(sigma, A), -1)
    f0 = poly_sub(poly_sub(poly_add(poly_add(U, V), sigma),
                           X), Y)
    L = poly_add(
        poly_add(poly_mul(A, poly_mul(poly_conjugate(e0), poly_conjugate([x]))),
                 poly_mul(d, poly_mul(poly_conjugate(c0), poly_conjugate([y])))),
        poly_add(poly_scale(poly_conjugate(poly_mul(poly_mul(b, e0), [y])), -1),
                 poly_scale(poly_mul(poly_mul(b, poly_conjugate([x])),
                                      poly_conjugate(c0)), -1)))
    mixed = poly_mul(poly_mul(b, e0), poly_conjugate(c0))
    C = poly_add(
        poly_sub(poly_sub(poly_mul(Delta, f0), poly_mul(A, poly_norm(e0))),
                 poly_mul(d, poly_norm(c0))),
        poly_scale([(coefficient[0], Q(0)) for coefficient in mixed], 2))
    C = [(coefficient[0], Q(0)) for coefficient in C]
    M = poly_sub(poly_norm(L), poly_mul(K, C))
    return A, Delta, K, L, C, M


def check_continuum_ray_certificate():
    left, right = Q(1, 4), Q(3, 8)
    A, Delta, K, L, C, M = symbolic_fixed_ray()
    assert poly_real(A) == [Q(-5, 4), Q(0), Q(5)]
    assert poly_real(Delta) == [Q(5, 16), Q(7, 2), Q(-15), Q(0), Q(25)]
    assert poly_real(K) == [Q(0), Q(0), Q(25, 4), Q(0), Q(-25)]
    assert L == [
        (Q(0), Q(0)), (Q(-15, 4), Q(55, 16)),
        (Q(9, 4), Q(-8)), (Q(10), Q(5, 4))]
    assert poly_real(C) == [Q(65, 16), Q(-53, 4), Q(115, 8),
                            Q(35), Q(-475, 4), Q(0), Q(125)]
    assert poly_real(M) == [Q(0), Q(0), Q(125, 256), Q(175, 16),
                            Q(115, 8), Q(-525), Q(9625, 8), Q(875),
                            Q(-3750), Q(0), Q(3125)]

    a_bern = bernstein_coefficients(A, left, right)
    delta_bern = bernstein_coefficients(Delta, left, right)
    k_bern = bernstein_coefficients(K, left, right)
    c_bern = bernstein_coefficients(C, left, right)
    m_bern = bernstein_coefficients(M, left, right)
    assert a_bern == [Q(-15, 16), Q(-25, 32), Q(-35, 64)]
    assert delta_bern == [Q(89, 256), Q(139, 512), Q(185, 1024),
                          Q(179, 2048), Q(41, 4096)]
    assert k_bern == [Q(75, 256), Q(175, 512), Q(1175, 3072),
                      Q(825, 2048), Q(1575, 4096)]
    assert c_bern == [Q(7217, 4096), Q(40133, 24576),
                      Q(24701, 16384), Q(45267, 32768),
                      Q(245771, 196608), Q(436477, 393216),
                      Q(251717, 262144)]
    assert m_bern == [Q(39605, 1048576), Q(73247, 2097152),
                      Q(1171813, 37748736), Q(661597, 25165824),
                      Q(2461107, 117440512), Q(32630705, 2113929216),
                      Q(14367329, 1409286144), Q(2299597, 402653184),
                      Q(5787037, 2415919104), Q(269247, 536870912),
                      Q(75645, 1073741824)]
    assert all(value < 0 for value in a_bern)
    assert all(value > 0 for value in delta_bern+k_bern+c_bern+m_bern)

    # Endpoint values are included explicitly in the exact Bernstein proof.
    assert poly_eval(A, left) == (Q(-15, 16), Q(0))
    assert poly_eval(A, right) == (Q(-35, 64), Q(0))
    assert poly_eval(Delta, left) == (Q(89, 256), Q(0))
    assert poly_eval(Delta, right) == (Q(41, 4096), Q(0))
    assert poly_eval(K, left) == (Q(75, 256), Q(0))
    assert poly_eval(K, right) == (Q(1575, 4096), Q(0))
    assert poly_eval(C, left) == (Q(7217, 4096), Q(0))
    assert poly_eval(C, right) == (Q(251717, 262144), Q(0))
    assert poly_eval(M, left) == (m_bern[0], Q(0))
    assert poly_eval(M, right) == (m_bern[-1], Q(0))

    min_M = min(m_bern)
    assert min_M == Q(75645, 1073741824)
    max_K = Q(25, 64)  # x(1/4-x) <= 1/64 for x=t^2.
    assert min_M/(max_K**2) > Q(1, 2500)
    # For w=0, |center|^2-radius^2=C/K, so C>0 excludes zero.
    assert min(c_bern) == Q(251717, 262144) > 0

    l_re = [(z[0], Q(0)) for z in L]
    l_im = [(z[1], Q(0)) for z in L]
    l_re_prime, l_im_prime = poly_derivative(l_re), poly_derivative(l_im)
    assert abs_polynomial_bound(l_re, right) == Q(9, 4)
    assert abs_polynomial_bound(l_im, right) == Q(5079, 2048) < Q(5, 2)
    assert abs_polynomial_bound(l_re_prime, right) == Q(309, 32) < 10
    assert abs_polynomial_bound(l_im_prime, right) == Q(2551, 256) < 10
    k_prime = poly_derivative(K)
    assert abs_polynomial_bound(k_prime, right) == Q(1275, 128) < 10
    k_min = Q(175, 1024)
    assert k_min > Q(1, 6)
    # |L|<5, |L'|<20, 1/K<6, |K'|<10 give |center'|<1920<2000.
    assert Q(9, 4)+Q(5, 2) < 5
    center_lipschitz = 2000
    parameter_step = Q(1, 100000)
    assert center_lipschitz*parameter_step == Q(1, 50)
    assert Q(1, 50) < Q(1, 25)  # displacement < sum of radii.

    endpoints = ((Q(-1), Q(0)), (Q(-1, 2), Q(1)),
                 (Q(1, 2), Q(-1, 2)), (Q(1), Q(1, 2)))
    replay_parameters = (left, Q(9, 32), Q(5, 16), Q(11, 32), right)
    for t in replay_parameters:
        lam = (t, -2*t)
        data = disk_data(*endpoints, lam)
        scalar_values = tuple(poly_eval(p, t) for p in (A, Delta, K, C))
        assert all(value[1] == 0 for value in scalar_values)
        predicted = (scalar_values[0][0], scalar_values[1][0],
                     scalar_values[2][0], poly_eval(L, t), scalar_values[3][0])
        assert data == predicted
        center, radius2 = forbidden_disk(data)
        coeffs = polynomial(5, (*endpoints[:3], center, endpoints[3]))
        block = formula_block(coeffs, lam)
        assert block == actual_block(coeffs, lam)
        assert negative_definite(block) and negative_inertia(block) == 3
        assert norm2(center) > radius2  # equivalently C/K > 0 at w=0.

    # A<0 and Delta,K,M>0 throughout. Every disk is valid,
    # and disks with parameter gap <= 1/100000 overlap strictly.
    return len(delta_bern), len(m_bern)


if __name__ == "__main__":
    print("General quadratic determinant checks:", check_general_identity())
    print("Exact forbidden-disk checks:", check_exact_disk_example())
    print("Nonsymmetric disk witness checks:", check_nonsymmetric_witness())
    print("Gaussian target-grid disks:", check_gaussian_target_grid())
    print("Rational-ray disk chain:", check_rational_ray_grid())
    print("Continuum ray Bernstein certificates:", check_continuum_ray_certificate())
