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


def check_all_higher_caps():
    checked = 0
    for q in range(1, 11):
        for k in range(1, q + 1):
            for n in (q + 1, q + 2, 2*q + 1):
                for d in range(2, 7):
                    cap, index, order = d*q, d*k, d*n
                    top, bottom = 2*(d - 1)*n - q + k, (d - 1)*(n - k) - (q - k)
                    assert 0 <= bottom <= top
                    original = goodman_weight(q, k, n)
                    left_product = comb(n + q, n - k) * comb(n - k - 1, q - k)
                    right_count = comb(2*order - 1, order - index)
                    assert right_count >= left_product * comb(top, bottom) >= left_product
                    assert original == Q(2*k, n + k) * left_product
                    assert goodman_weight(order - 1, index, order) == Q(2*k, n + k) * right_count
                    previous_ratio = None
                    for p in range(cap, order):
                        current = goodman_weight(p, index, order)
                        assert current >= original
                        if p + 1 < order:
                            ratio = Q(order**2 - (p + 1)**2, (p + 1)**2 - index**2)
                            assert goodman_weight(p + 1, index, order) / current == ratio
                            if previous_ratio is not None:
                                assert ratio <= previous_ratio
                            previous_ratio = ratio
                        checked += 1
    return checked


if __name__ == "__main__":
    print(f"Verified {check_residual()} exact residual-cap transfer comparisons")
    print(f"Verified {check_all_higher_caps()} exact higher-cap transfer comparisons")
