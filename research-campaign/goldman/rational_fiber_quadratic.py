"""Exact p=1 tests for the quadratic two-by-two Schur-Cohn block."""

from fractions import Fraction as Q
from itertools import product

from mobius_complex_quartic import scale
from polynomial_grid import add, mul
from rational_fiber_inertia import ZERO, conjugate, kernel_matrix, negative_inertia


PHASES = ((Q(1), Q(0)), (Q(-1), Q(0)), (Q(0), Q(1)), (Q(0), Q(-1)))
MAGNITUDES = (Q(1, 4), Q(1, 2), Q(1), Q(3, 2))


def norm2(z):
    return z[0]**2 + z[1]**2


def sub(a, b):
    return add(a, scale(b, -1))


def determinant2(block):
    return block[0][0][0]*block[1][1][0] - norm2(block[0][1])


def polynomial(n, alpha, beta, gamma, phases, middle):
    phase_a, phase_1, phase_tail = phases
    values = [ZERO for _ in range(n + 1)]
    values[1] = scale(phase_1, beta)
    values[n-1] = scale(phase_tail, gamma)
    values[n] = scale(phase_a, alpha)
    values[2] = add(values[2], middle)
    return values


def schur_block(coefficients, lam):
    fiber = list(coefficients)
    fiber[0] = scale(lam, -1)
    full = kernel_matrix(fiber)
    return [row[:2] for row in full[:2]]


def formula_block(alpha, beta, gamma, phases, lam):
    phase_a, phase_1, phase_tail = phases
    a_n = scale(phase_a, alpha)
    a_1 = scale(phase_1, beta)
    tail = scale(phase_tail, gamma)
    h00 = (norm2(lam) - alpha**2, Q(0))
    h01 = sub(scale(mul(lam, conjugate(a_1)), -1),
              mul(conjugate(a_n), tail))
    h11 = (beta**2 + norm2(lam) - gamma**2 - alpha**2, Q(0))
    return [[h00, h01], [conjugate(h01), h11]]


def witness(alpha, beta, gamma, phases, kind):
    if kind == "leading":
        assert alpha > beta
        return ZERO
    assert kind == "tail" and gamma > beta
    phase_a, phase_1, phase_tail = phases
    phase_product = mul(phase_a, mul(conjugate(phase_1), conjugate(phase_tail)))
    radius = alpha*beta/gamma
    return scale(conjugate(phase_product), -radius)


def check_violations():
    phase_triples = tuple(product(PHASES, repeat=3))
    middle_values = (ZERO, (Q(1000), Q(-1000, 3)))
    cases = 0
    for n in (4, 7):
        for phases in phase_triples:
            for gamma in (Q(1, 4), Q(1), Q(3, 2)):
                alpha, beta = Q(3, 2), Q(1)
                for middle in middle_values:
                    coefficients = polynomial(n, alpha, beta, gamma, phases, middle)
                    lam = witness(alpha, beta, gamma, phases, "leading")
                    block = schur_block(coefficients, lam)
                    assert block == formula_block(alpha, beta, gamma, phases, lam)
                    assert block[0][0][0] < 0
                    assert determinant2(block) > 0
                    assert negative_inertia(block) == 2
                    cases += 1
            for alpha in (Q(1, 4), Q(1), Q(3, 2)):
                beta, gamma = Q(1), Q(3, 2)
                for middle in middle_values:
                    coefficients = polynomial(n, alpha, beta, gamma, phases, middle)
                    lam = witness(alpha, beta, gamma, phases, "tail")
                    block = schur_block(coefficients, lam)
                    assert block == formula_block(alpha, beta, gamma, phases, lam)
                    assert block[0][0][0] < 0
                    assert determinant2(block) == (alpha**2-norm2(lam))**2
                    assert determinant2(block) > 0
                    assert negative_inertia(block) == 2
                    cases += 1
    return cases


def check_boundary():
    phases = tuple(PHASES[(2*i+1) % len(PHASES)] for i in range(3))
    checks = 0
    for n in (4, 7):
        alpha = beta = Q(1)
        gamma = Q(3, 2)
        coefficients = polynomial(n, alpha, beta, gamma, phases, (Q(37), Q(-19)))
        block = schur_block(coefficients, ZERO)
        assert block == formula_block(alpha, beta, gamma, phases, ZERO)
        assert determinant2(block) == 0
        assert block[0][0][0] < 0
        checks += 1

        alpha, beta, gamma = Q(2, 3), Q(1), Q(1)
        phase_a, phase_1, phase_tail = phases
        phase_product = mul(phase_a, mul(conjugate(phase_1), conjugate(phase_tail)))
        lam = scale(conjugate(phase_product), -alpha)
        coefficients = polynomial(n, alpha, beta, gamma, phases, (Q(-11), Q(5)))
        block = schur_block(coefficients, lam)
        assert block == formula_block(alpha, beta, gamma, phases, lam)
        assert norm2(lam) == alpha**2
        assert block[0][0][0] == 0
        assert determinant2(block) == 0
        checks += 1
    return checks


if __name__ == "__main__":
    print("Strict quadratic-block obstructions:", check_violations())
    print("Equality boundary checks:", check_boundary())
