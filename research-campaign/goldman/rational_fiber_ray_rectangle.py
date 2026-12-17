"""Exact two-parameter Bernstein certificate for a target neighborhood."""

from fractions import Fraction as Q
from math import comb

from mobius_complex_quartic import scale
from polynomial_grid import add, mul
from rational_fiber_cubic_region import (actual_block, disk_data, forbidden_disk,
                                          formula_block, negative_definite,
                                          negative_inertia, norm2, polynomial,
                                          sub)
from rational_fiber_inertia import conjugate


ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def trim(p):
    return {ij: z for ij, z in p.items() if z != ZERO}


def const(z):
    return {} if z == ZERO else {(0, 0): z}


def var_t():
    return {(1, 0): ONE}


def var_u():
    return {(0, 1): ONE}


def padd(a, b):
    out = dict(a)
    for ij, z in b.items():
        out[ij] = add(out.get(ij, ZERO), z)
    return trim(out)


def pscale(a, scalar):
    return trim({ij: scale(z, scalar) for ij, z in a.items()})


def psub(a, b):
    return padd(a, pscale(b, -1))


def pmul(a, b):
    out = {}
    for (i, j), z in a.items():
        for (k, ell), w in b.items():
            ij = (i+k, j+ell)
            out[ij] = add(out.get(ij, ZERO), mul(z, w))
    return trim(out)


def pconj(a):
    return {ij: conjugate(z) for ij, z in a.items()}


def pnorm(a):
    out = pmul(a, pconj(a))
    assert all(z[1] == 0 for z in out.values())
    return out


def real_coeffs(a):
    assert all(z[1] == 0 for z in a.values())
    return {ij: z[0] for ij, z in a.items()}


def pderiv(a, axis):
    out = {}
    for (i, j), z in a.items():
        power = (i, j)[axis]
        if power:
            ij = (i-1, j) if axis == 0 else (i, j-1)
            out[ij] = scale(z, power) if isinstance(z, tuple) else z*power
    return trim(out)


def affine_univariate(coeff, lo, width):
    """Substitute x=lo+width*s in a univariate Fraction polynomial."""
    out = [Q(0)]
    power = [Q(1)]
    affine = [lo, width]
    for c in coeff:
        if len(out) < len(power):
            out.extend([Q(0)]*(len(power)-len(out)))
        for i, z in enumerate(power):
            out[i] += c*z
        new = [Q(0)]*(len(power)+1)
        for i, z in enumerate(power):
            new[i] += z*lo
            new[i+1] += z*width
        power = new
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def bernstein2(poly, t_interval, u_interval):
    """Tensor Bernstein coefficients after mapping the rectangle to [0,1]^2."""
    ta, tb = t_interval
    ua, ub = u_interval
    nt = max((i for i, _ in poly), default=0)
    nu = max((j for _, j in poly), default=0)
    # First substitute t=ta+(tb-ta)s and u=ua+(ub-ua)r by exact binomial expansion.
    power = {}
    for (i, j), c in poly.items():
        for k in range(i+1):
            tk = c*comb(i, k)*ta**(i-k)*(tb-ta)**k
            for ell in range(j+1):
                key = (k, ell)
                power[key] = power.get(key, Q(0)) + tk*comb(j, ell)*ua**(j-ell)*(ub-ua)**ell
    return [[sum(power.get((i, j), Q(0))*Q(comb(k, i), comb(nt, i))
                 * Q(comb(ell, j), comb(nu, j))
                 for i in range(k+1) for j in range(ell+1))
             for ell in range(nu+1)] for k in range(nt+1)]


def evaluate(poly, t, u):
    return sum(c*t**i*u**j for (i, j), c in poly.items())


def symbolic_rectangle():
    # Fixed endpoints (a1,a2,a[n-1],a[n]) and lambda=t(1-2i)+u, u real.
    a1, a2, x, y = ((Q(-1), Q(0)), (Q(-1, 2), Q(1)),
                    (Q(1, 2), Q(-1, 2)), (Q(1), Q(1, 2)))
    t, u = var_t(), var_u()
    # lambda=(t+u,-2t) in Gaussian-rational coordinates.
    lam = {(1, 0): (Q(1), Q(-2)), (0, 1): ONE}
    sigma = pnorm(lam)
    U, V, X, Y = (const((norm2(z), Q(0))) for z in (a1, a2, x, y))
    A = psub(sigma, Y)
    d = psub(psub(padd(U, sigma), X), Y)
    b = psub(pscale(pmul(lam, const(conjugate(a1))), -1),
             const(mul(conjugate(y), x)))
    c0 = pscale(pmul(lam, const(conjugate(a2))), -1)
    e0 = psub(psub(const(mul(a1, conjugate(a2))),
                    pmul(lam, const(conjugate(a1)))),
              const(mul(conjugate(y), x)))
    Delta = psub(pmul(A, d), pnorm(b))
    K = pscale(pmul(sigma, A), -1)
    f0 = psub(psub(padd(padd(U, V), sigma), X), Y)
    L = padd(
        padd(pmul(A, pmul(pconj(e0), const(conjugate(x)))),
             pmul(d, pmul(pconj(c0), const(conjugate(y))))),
        padd(pscale(pconj(pmul(pmul(b, e0), const(y))), -1),
             pscale(pmul(pmul(b, const(conjugate(x))), pconj(c0)), -1)))
    mixed = pmul(pmul(b, e0), pconj(c0))
    C = padd(psub(psub(pmul(Delta, f0), pmul(A, pnorm(e0))),
                  pmul(d, pnorm(c0))),
             pscale({ij: (z[0], Q(0)) for ij, z in mixed.items()}, 2))
    C = {ij: (z[0], Q(0)) for ij, z in C.items()}
    M = psub(pnorm(L), pmul(K, C))
    return tuple(real_coeffs(p) for p in (A, Delta, K, C, M)), L


def absolute_rect_bound(poly, t_max, u_max):
    return sum(abs(c)*t_max**i*u_max**j for (i, j), c in poly.items())


def check_rectangle(epsilon=Q(11556473, 819200000)):
    t_interval = (Q(1, 4), Q(3, 8))
    u_interval = (-epsilon, epsilon)
    (A, Delta, K, C, M), L = symbolic_rectangle()
    bern = {name: bernstein2(poly, t_interval, u_interval)
            for name, poly in (('A', A), ('Delta', Delta), ('K', K),
                               ('C', C), ('M', M))}
    assert all(z < 0 for row in bern['A'] for z in row)
    assert all(z > 0 for name in ('Delta', 'K', 'C', 'M')
               for row in bern[name] for z in row)

    mins = {name: min(z for row in matrix for z in row)
            for name, matrix in bern.items()}
    max_k = max(z for row in bern['K'] for z in row)
    assert mins['Delta'] > Q(1, 10**11)
    assert max_k < Q(41, 100)
    assert mins['K'] > Q(1, 4)
    assert mins['C'] > Q(1, 2)
    assert mins['M'] > Q(1, 10**22)
    radius_lower = Q(1, 10**11)
    assert mins['M']/(max_k**2) > radius_lower**2

    tmax = Q(3, 8)
    l_re = {ij: z[0] for ij, z in L.items() if z[0]}
    l_im = {ij: z[1] for ij, z in L.items() if z[1]}
    abs_L = (absolute_rect_bound(l_re, tmax, epsilon)
             + absolute_rect_bound(l_im, tmax, epsilon))
    L_t = (absolute_rect_bound(pderiv(l_re, 0), tmax, epsilon)
           + absolute_rect_bound(pderiv(l_im, 0), tmax, epsilon))
    L_u = (absolute_rect_bound(pderiv(l_re, 1), tmax, epsilon)
           + absolute_rect_bound(pderiv(l_im, 1), tmax, epsilon))
    K_t = absolute_rect_bound(pderiv(K, 0), tmax, epsilon)
    K_u = absolute_rect_bound(pderiv(K, 1), tmax, epsilon)
    assert abs_L < 5 and L_t < 20 and L_u < 8
    assert K_t < 11 and K_u < 3
    center_t_bound = L_t*4 + abs_L*K_t*16
    center_u_bound = L_u*4 + abs_L*K_u*16
    assert center_t_bound < 1000 and center_u_bound < 1000
    step = Q(1, 10**14)
    assert (center_t_bound+center_u_bound)*step < 2*radius_lower

    # Independent exact checks against the scalar disk formula and full block.
    a1, a2, x, y = ((Q(-1), Q(0)), (Q(-1, 2), Q(1)),
                    (Q(1, 2), Q(-1, 2)), (Q(1), Q(1, 2)))
    samples = ((Q(1, 4), -epsilon), (Q(1, 4), epsilon),
               (Q(5, 16), Q(0)), (Q(3, 8), -epsilon),
               (Q(3, 8), epsilon))
    for t0, u0 in samples:
        lam = (t0+u0, -2*t0)
        data = disk_data(a1, a2, x, y, lam)
        pred_scalar = [evaluate(poly, t0, u0)
                       for poly in (A, Delta, K, C)]
        assert data[:3] == tuple(pred_scalar[:3])
        Lval = (sum(z[0]*t0**i*u0**j for (i, j), z in L.items()),
                sum(z[1]*t0**i*u0**j for (i, j), z in L.items()))
        assert data[3] == Lval and data[4] == pred_scalar[3]
        center, radius2 = forbidden_disk(data)
        coeffs = polynomial(5, (a1, a2, x, center, y))
        block = formula_block(coeffs, lam)
        assert block == actual_block(coeffs, lam)
        assert negative_definite(block) and negative_inertia(block) == 3
        assert norm2(center) > radius2  # origin excluded because C/K > 0.

    return bern, mins, (max_k, abs_L, L_t, L_u, K_t, K_u,
                         center_t_bound, center_u_bound)


def check_width_sweep():
    passed, rejected = [], []
    for n in (2000, 1000, 500, 200, 100, 50, 20, 10):
        try:
            check_rectangle(Q(1, n))
            passed.append(n)
        except AssertionError:
            epsilon = Q(1, n)
            (A, Delta, K, C, M), _ = symbolic_rectangle()
            rectangle = ((Q(1, 4), Q(3, 8)), (-epsilon, epsilon))
            certs = [bernstein2(poly, *rectangle)
                     for poly in (A, Delta, K, C, M)]
            assert all(z < 0 for row in certs[0] for z in row)
            assert all(z > 0 for cert in (certs[2], certs[3])
                       for row in cert for z in row)
            assert min(z for row in certs[1] for z in row) < 0
            assert min(z for row in certs[4] for z in row) < 0
            rejected.append(n)
    assert passed == [2000, 1000, 500, 200, 100]
    assert rejected == [50, 20, 10]
    return passed, rejected


def check_bisected_upper_obstruction():
    epsilon = Q(924517849, 65536000000)
    (A, Delta, K, C, M), _ = symbolic_rectangle()
    beta = bernstein2(M, (Q(1, 4), Q(3, 8)), (-epsilon, epsilon))[9][10]
    assert beta == Q(
        -4436663601218448546710504617344709985128371034569244586216356765937122786616983076141837107665999,
        1461501637330902918203684832716283019655932542976000000000000000000000000000000000000000000000000000000000000)
    assert beta < 0
    delta_corner = evaluate(Delta, Q(3, 8), epsilon)
    assert delta_corner == Q(
        -1285859758742594087342330130586399,
        18446744073709551616000000000000000000000000)
    assert delta_corner < 0
    return epsilon, beta, delta_corner


def check_subdivided_width_50():
    epsilon = Q(1, 50)
    t_lo, t_hi = Q(1, 4), Q(3, 8)
    (A, Delta, K, C, M), L = symbolic_rectangle()
    names, polys = ('A', 'Delta', 'K', 'C', 'M'), (A, Delta, K, C, M)
    records = []
    for t_slabs in (1, 2):
        t_edges = [t_lo+(t_hi-t_lo)*Q(i, t_slabs)
                   for i in range(t_slabs+1)]
        for u_slabs in (2, 4, 8):
            u_edges = [-epsilon+2*epsilon*Q(j, u_slabs)
                       for j in range(u_slabs+1)]
            minima = {name: None for name in names}
            maxima = {name: None for name in names}
            for i in range(t_slabs):
                for j in range(u_slabs):
                    rect = ((t_edges[i], t_edges[i+1]),
                            (u_edges[j], u_edges[j+1]))
                    for name, poly in zip(names, polys):
                        beta = bernstein2(poly, *rect)
                        values = [z for row in beta for z in row]
                        lo, hi = min(values), max(values)
                        minima[name] = lo if minima[name] is None else min(minima[name], lo)
                        maxima[name] = hi if maxima[name] is None else max(maxima[name], hi)
            assert all(z < 0 for z in (minima['A'], maxima['A']))
            assert minima['K'] > 0 and minima['C'] > 0
            assert minima['Delta'] == Q(-6874919, 1600000000)
            if t_slabs == 1:
                assert minima['M'] == Q(-8943173105670947887,
                                        51200000000000000000000)
            else:
                assert minima['M'] == Q(-16527916893317076073,
                                        204800000000000000000000)
            records.append((t_slabs, u_slabs, minima, maxima))

    # This is an actual bad pivot at a target in the rectangle, not just
    # a negative Bernstein control coefficient: the corner value is exact.
    delta_corner = evaluate(Delta, t_hi, epsilon)
    assert delta_corner == Q(-6874919, 1600000000)

    # The algebraic disk center remains well-defined because K>0. Its
    # derivative bounds are recorded, although Delta<0 invalidates this
    # leading-principal-minor disk as a valence obstruction at this target.
    k_min = Q(28687659, 100000000)
    assert k_min == min(r[2]['K'] for r in records)
    tmax = t_hi
    l_re = {ij: z[0] for ij, z in L.items() if z[0]}
    l_im = {ij: z[1] for ij, z in L.items() if z[1]}
    abs_L = (absolute_rect_bound(l_re, tmax, epsilon)
             + absolute_rect_bound(l_im, tmax, epsilon))
    L_t = (absolute_rect_bound(pderiv(l_re, 0), tmax, epsilon)
           + absolute_rect_bound(pderiv(l_im, 0), tmax, epsilon))
    L_u = (absolute_rect_bound(pderiv(l_re, 1), tmax, epsilon)
           + absolute_rect_bound(pderiv(l_im, 1), tmax, epsilon))
    K_t = absolute_rect_bound(pderiv(K, 0), tmax, epsilon)
    K_u = absolute_rect_bound(pderiv(K, 1), tmax, epsilon)
    center_t = L_t/k_min + abs_L*K_t/k_min**2
    center_u = L_u/k_min + abs_L*K_u/k_min**2
    assert abs_L < 5 and L_t < 20 and L_u < 8
    assert K_t < 11 and K_u < 3
    assert center_t < 673 and center_u < 151
    # No uniform positive radius is certified: M's subbox Bernstein minima
    # are negative, and the Delta pivot already fails at the corner.
    return records, delta_corner, (k_min, center_t, center_u)


if __name__ == '__main__':
    epsilon = Q(11556473, 819200000)
    cert, mins, bounds = check_rectangle(epsilon)
    print('Rectangle epsilon:', epsilon)
    for key, matrix in cert.items():
        vals = [z for row in matrix for z in row]
        print(key, 'degree', len(matrix)-1, len(matrix[0])-1,
              'Bernstein range', min(vals), max(vals))
    print('Exact overlap bounds:', mins['M'], bounds)
    print('Width sweep (pass, reject):', check_width_sweep())
    print('Adjacent wider-box obstruction:', check_bisected_upper_obstruction())
    records, corner, center_bounds = check_subdivided_width_50()
    print('Subdivided epsilon=1/50 corner Delta:', corner)
    for t_slabs, u_slabs, mins, _ in records:
        print('Subboxes', t_slabs, 'x', u_slabs,
              'min Delta/K/C/M:',
              mins['Delta'], mins['K'], mins['C'], mins['M'])
    print('Epsilon=1/50 center bounds:', center_bounds)
