"""OpenAI Codex. Exact phase bounds for valence five."""

from fractions import Fraction as Q
from math import comb, factorial, prod

from mobius_four_valent_tail import absolute_lower, cover, isolate_slopes
from mobius_small_valence import rational_sine_upper
from mobius_trivalent_finite import phase_norm_square_lower, phase_real_lower, square_root_lower


def weight_ratios(p, n):
    return [Q(k, p) * comb(2*p, p-k) * Q(n*n-p*p, n*n-k*k) for k in range(1, p)]


def uniform_degree_tail(p, first_m):
    scale = Q(22*p, 7)
    q = scale / first_m
    low_base = [prod(Q(1) - Q(i, first_m - 1) for i in range(k)) / Q(factorial(k + 1))
                for k in range(p)]
    high_base = [Q(1, factorial(k + 1)) for k in range(p)]
    weight = [*weight_ratios(p, p + 1), Q(1)]

    def probe(left, right, low, high):
        if low > scale * (1 - left**2) / (1 - q*right):
            return True
        allowance = Q(0)
        max_majorant = Q(0)
        for degree in range(p):
            signed_low, signed_high, positive_high = Q(0), Q(0), Q(0)
            for k in range(degree + 1):
                lo = comb(degree, k) * low_base[k] * left**(degree - k) * low**k
                hi = comb(degree, k) * high_base[k] * right**(degree - k) * high**k
                positive_high += hi
                if k % 2:
                    signed_low -= hi
                    signed_high -= lo
                else:
                    signed_low += lo
                    signed_high += hi
            allowance += weight[degree] * absolute_lower(signed_low, signed_high)
            if degree == p - 1:
                max_majorant = positive_high
        return max_majorant <= allowance

    return cover(probe, 4*p)


def finite_degree(p, m):
    q = rational_sine_upper(p, m) if m > 2*p else None
    base = [Q(comb(m - 1, k), (k + 1) * (m - 1)**k) for k in range(p)]
    weight = [*weight_ratios(p, p + 1), Q(1)]
    slopes = [[]]
    for degree in range(1, p):
        poly = [(-1)**k * comb(degree, k) * base[k] for k in range(degree, -1, -1)]
        slopes.append(isolate_slopes(poly))

    def probe(left, right, low, high):
        real_lower = phase_real_lower(m, q, left, right, low, high)
        if real_lower is None:
            return True
        allowance = Q(0)
        for coefficient_weight, coefficient_slopes in zip(weight, slopes):
            factor_product = prod(phase_norm_square_lower(left, right, low, real_lower, lo, hi)
                                  for lo, hi in coefficient_slopes)
            allowance += coefficient_weight * square_root_lower(Q(factor_product))
        majorant = sum(comb(p - 1, k) * base[k] * right**(p - 1 - k) * high**k for k in range(p))
        return majorant <= allowance

    return cover(probe, min(4*p, 2*(m - 1)))


if __name__ == "__main__":
    p, split = 5, 250
    print(f"Uniform m ≥ {split}", *uniform_degree_tail(p, split), flush=True)
    leaves, depth = 0, 0
    for m in range(2, split):
        local_leaves, local_depth = finite_degree(p, m)
        leaves += local_leaves
        depth = max(depth, local_depth)
        if m % 10 == 0:
            print(m, leaves, depth, flush=True)
    print(f"Verified {leaves} finite-degree leaves, depth ≤ {depth}")
