"""Exact p=2 Schur-Cohn 3x3 block and exploratory target search."""

from fractions import Fraction as Q
from itertools import product

from mobius_complex_quartic import scale
from polynomial_grid import add, mul
from rational_fiber_inertia import ZERO, conjugate, gaussian_sum, kernel_matrix, negative_inertia


def sub(a, b):
    return add(a, scale(b, -1))


def norm2(a):
    return a[0]**2 + a[1]**2


def adjoint(a):
    return [[conjugate(a[j][i]) for j in range(len(a))] for i in range(len(a))]


def matmul(a, b):
    return [[gaussian_sum(mul(x, y) for x, y in zip(row, col))
             for col in zip(*b)] for row in a]


def formula_block(coeffs, lam):
    n = len(coeffs)-1
    a1, a2 = coeffs[1], coeffs[2]
    tail1, tail2, lead = coeffs[n-1], coeffs[n-2], coeffs[n]
    L = [[scale(lam, -1), ZERO, ZERO],
         [a1, scale(lam, -1), ZERO],
         [a2, a1, scale(lam, -1)]]
    S = [[conjugate(lead), ZERO, ZERO],
         [conjugate(tail1), conjugate(lead), ZERO],
         [conjugate(tail2), conjugate(tail1), conjugate(lead)]]
    LL = matmul(L, adjoint(L))
    SS = matmul(S, adjoint(S))
    return [[sub(LL[i][j], SS[i][j]) for j in range(3)] for i in range(3)]


def explicit_entries(coeffs, lam):
    n = len(coeffs)-1
    a1, a2 = coeffs[1], coeffs[2]
    x, w, y = coeffs[n-1], coeffs[n-2], coeffs[n]
    r2 = norm2(lam)
    h00 = (r2-norm2(y), Q(0))
    h01 = sub(scale(mul(lam, conjugate(a1)), -1), mul(conjugate(y), x))
    h02 = sub(scale(mul(lam, conjugate(a2)), -1), mul(conjugate(y), w))
    h11 = (norm2(a1)+r2-norm2(x)-norm2(y), Q(0))
    h12 = sub(sub(sub(mul(a1, conjugate(a2)),
                         mul(lam, conjugate(a1))),
                     mul(conjugate(x), w)), mul(conjugate(y), x))
    h22 = (norm2(a1)+norm2(a2)+r2-norm2(w)-norm2(x)-norm2(y), Q(0))
    return [[h00, h01, h02],
            [conjugate(h01), h11, h12],
            [conjugate(h02), conjugate(h12), h22]]


def polynomial(n, endpoint, middle=()):
    # endpoint=(a1,a2,a[n-1],a[n-2],a[n]); arbitrary middle coefficients
    endpoint = tuple(z if isinstance(z, tuple) else (z, Q(0)) for z in endpoint)
    a1, a2, tail1, tail2, lead = endpoint
    c = [ZERO for _ in range(n+1)]
    c[1], c[2], c[n-1], c[n-2], c[n] = a1, a2, tail1, tail2, lead
    for j, z in zip(range(3, n-2), middle):
        c[j] = z
    return c


def actual_block(coeffs, lam):
    fiber = list(coeffs)
    fiber[0] = scale(lam, -1)
    H = kernel_matrix(fiber)
    return [row[:3] for row in H[:3]]


def det3(H):
    a, b, c = H[0]
    _, d, e = H[1]
    _, _, f = H[2]
    return (a[0]*d[0]*f[0] - a[0]*norm2(e) - norm2(b)*f[0]
            - d[0]*norm2(c) + 2*(mul(mul(b, e), conjugate(c))[0]))


def equal_slice_determinant(t, lam):
    rho = norm2(lam)
    A = lam[0]-rho
    return 4*A*(rho+t*lam[0]) + rho*(1-rho)*(t*t-rho)


def negative_definite(H):
    a, b = H[0][0][0], H[0][1]
    d = H[1][1][0]
    minor2 = a*d - norm2(b)
    determinant = det3(H)
    assert all(H[i][j] == conjugate(H[j][i]) for i in range(3) for j in range(3))
    return a < 0 and minor2 > 0 and determinant < 0


def check_formula():
    q = (Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1))
    g = tuple((r, i) for r, i in product(q, (Q(0), Q(1, 2))))
    cases = 0
    for n in (5, 7):
        for k in range(100):
            endpoint = (g[(3*k+1) % len(g)], g[(7*k+2) % len(g)],
                        g[(11*k+3) % len(g)], g[(13*k+4) % len(g)],
                        g[(17*k+5) % len(g)])
            middle = tuple(g[(19*k+j) % len(g)] for j in range(n-5))
            coeffs = polynomial(n, endpoint, middle)
            for lam in (ZERO, (Q(1, 3), Q(-1, 2)), (Q(-2, 3), Q(1, 4))):
                assert formula_block(coeffs, lam) == explicit_entries(coeffs, lam)
                assert formula_block(coeffs, lam) == actual_block(coeffs, lam)
                cases += 1
    return cases


def check_equal_endpoint_slice():
    # a1=a2=a[n-1]=an=-c and a[n-2]=c*t. Other middle
    # coefficients do not occur in this leading block.
    interior_t = (Q(-15, 4), Q(-7, 2), Q(-2), Q(-1, 2), Q(-1, 100))
    outside_t = (Q(-5), Q(-4), Q(0), Q(1))
    scales = (Q(1, 3), Q(1), Q(5, 2))
    strict = boundary = complex_cases = 0
    for n, c in product((5, 7), scales):
        for t in interior_t:
            # The determinant factorization gives a small rational s>0
            # with s<1, s+t<0 and the final factor negative.
            s = next(Q(k, 10000) for k in range(1, 10000)
                     if Q(k, 10000) < 1 and Q(k, 10000)+t < 0
                     and Q(k, 10000)**2+Q(k, 10000)-4
                         -(Q(k, 10000)+1)*t < 0)
            endpoint = (-c, -c, -c, c*t, -c)
            middle = tuple(((Q(1000), Q(-1000, 3)) if j % 2 else (Q(17), Q(31)))
                           for j in range(n-5))
            coeffs = polynomial(n, endpoint, middle)
            B0 = formula_block(coeffs, ZERO)
            assert B0 == actual_block(coeffs, ZERO)
            assert B0 == [[(-c*c, Q(0)), (-c*c, Q(0)), (c*c*t, Q(0))],
                          [(-c*c, Q(0)), (-c*c, Q(0)), (c*c*t, Q(0))],
                          [(c*c*t, Q(0)), (c*c*t, Q(0)), (-c*c*t*t, Q(0))]]
            assert negative_inertia(B0) == 1
            lam = (c*s, Q(0))
            B = formula_block(coeffs, lam)
            assert B == actual_block(coeffs, lam)
            normalized = [[(entry[0]/(c*c), entry[1]/(c*c)) for entry in row]
                          for row in B]
            d, e, f = s*s-1, s-1, s+t
            expected = [[(d, Q(0)), (e, Q(0)), (f, Q(0))],
                        [(e, Q(0)), (d, Q(0)), (f, Q(0))],
                        [(f, Q(0)), (f, Q(0)), (s*s-t*t, Q(0))]]
            assert normalized == expected
            assert negative_definite(B)
            assert negative_inertia(B) == 3
            strict += 1

        # Outside the open forbidden interval, the exact real-target
        # factorization has nonpositive determinant for every 0<s<1.
        for t in outside_t:
            endpoint = (-c, -c, -c, c*t, -c)
            coeffs = polynomial(n, endpoint)
            for k in range(1, 20):
                s = Q(k, 20)
                lam = (c*s, Q(0))
                B = formula_block(coeffs, lam)
                assert B == actual_block(coeffs, lam)
                factor = s*(s+t)*(s*s+s-4-(s+1)*t)
                assert factor <= 0
                assert not negative_definite(B)
                boundary += 1
            for re, im in product((Q(-4, 5), Q(-2, 5), Q(0), Q(2, 5), Q(4, 5)), repeat=2):
                lam = (c*re, c*im)
                if norm2(lam) >= c*c:
                    continue
                B = formula_block(coeffs, lam)
                assert B == actual_block(coeffs, lam)
                assert det3(B) == c**6*equal_slice_determinant(t, (re, im))
                assert not negative_definite(B)
                complex_cases += 1
    return strict, boundary, complex_cases


if __name__ == "__main__":
    print("Exact formula checks:", check_formula())
    print("Equal-endpoint slice checks:", check_equal_endpoint_slice())
