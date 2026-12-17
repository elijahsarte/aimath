"""OpenAI Codex. Exact checks of Goodman scaling with a residual cap."""

from fractions import Fraction as Q
from math import comb, factorial


def goodman_weight(p, k, n):
    return Q(2*k*factorial(n + p), factorial(p + k)*factorial(p - k)
             * factorial(n - p - 1)*(n*n - k*k))


def check_residual():
    weight_checks = 0
    for q in range(1, 15):
        for k in range(1, q + 1):
            for n in (q + 1, q + 2, 2*q + 1):
                left_a = comb(n + q, n - k)
                left_b = comb(n - k, q - k)
                for d in range(1, 9):
                    for r in range(d):
                        p = d*q + r
                        factor = 1 - Q(r, d*(n - q))
                        assert factor >= Q(1, d)
                        right_a = comb(d*(n + q) + r, d*(n - k))
                        right_b = comb(d*(n - k), d*(q - k) + r)
                        residual_a = comb((d - 1)*(n + q) + r, (d - 1)*(n - k))
                        residual_b = comb((d - 1)*(n - k), (d - 1)*(q - k) + r)
                        assert right_a >= left_a*residual_a >= left_a*d
                        assert right_b >= left_b*residual_b >= left_b
                        old = goodman_weight(q, k, n)
                        lifted = goodman_weight(p, d*k, d*n)
                        assert lifted / old == factor * Q(right_a*right_b, left_a*left_b) >= 1
                        weight_checks += 1
    return weight_checks


if __name__ == "__main__":
    print(f"Verified {check_residual()} exact residual-cap transfer comparisons")
