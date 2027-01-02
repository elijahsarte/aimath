"""Exact checks for a Frobenius refinement of the endpoint bound."""

from fractions import Fraction as Q

from mobius_complex_quartic import scale
from polynomial_grid import add, mul
from rational_fiber_inertia import ZERO, conjugate, gaussian_sum, kernel_matrix, negative_inertia


def matmul(left, right):
    return [[gaussian_sum(mul(a, b) for a, b in zip(row, column))
             for column in zip(*right)] for row in left]


def adjoint(matrix):
    return [[conjugate(matrix[j][i]) for j in range(len(matrix))]
            for i in range(len(matrix))]


def endpoint_matrices(coefficients, p):
    n = len(coefficients) - 1
    A = [[ZERO for _ in range(p + 1)] for _ in range(p + 1)]
    S = [[ZERO for _ in range(p + 1)] for _ in range(p + 1)]
    for i in range(p + 1):
        for j in range(i + 1):
            shift = i - j
            if 1 <= shift <= p:
                A[i][j] = coefficients[shift]
                S[i][j] = conjugate(coefficients[n - shift])
            elif shift == 0:
                S[i][j] = conjugate(coefficients[n])
    return A, S


def check():
    # For each p, both endpoint blocks have every entry equal to 1/10.
    # The chosen leading coefficient lies strictly between the refined
    # Frobenius bound and the previous l1 bound.
    leading = {2: Q(7, 20), 3: Q(1, 2), 4: Q(13, 20), 5: Q(4, 5)}
    middle_values = (ZERO, (Q(1000), Q(0)), (Q(-1000, 3), Q(17)))
    checks = 0
    for p, a_n in leading.items():
        n = 2*p + 3
        alpha = Q(1, 10)
        # The squared Frobenius norm of either triangular endpoint matrix is
        # alpha^2 * sum_{j=1}^p (p+1-j).
        square_one_end = alpha**2 * (p*(p+1)//2)
        # The leading coefficient exceeds the sum of both Frobenius norms,
        # verified without floating point by squaring positive rationals.
        assert a_n > 0 and a_n**2 > 4*square_one_end
        assert a_n < 2*p*alpha
        for middle in middle_values:
            coefficients = [ZERO for _ in range(n + 1)]
            for j in range(1, p + 1):
                coefficients[j] = (alpha, Q(0))
                coefficients[n-j] = (alpha, Q(0))
            coefficients[p+1] = middle
            coefficients[n] = (a_n, Q(0))

            A, S = endpoint_matrices(coefficients, p)
            block = matmul(A, adjoint(A))
            other = matmul(S, adjoint(S))
            kernel = kernel_matrix(coefficients)
            for i in range(p + 1):
                for j in range(p + 1):
                    expected = add(block[i][j], scale(other[i][j], -1))
                    assert kernel[i][j] == expected
            assert negative_inertia([row[:p+1] for row in kernel[:p+1]]) == p+1
            checks += 1
    print(f"Verified {checks} exact endpoint-block identities and obstructions")


if __name__ == "__main__":
    check()
