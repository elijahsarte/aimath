"""OpenAI Codex. Rational box certificates for trivalent powers below degree 24."""

from fractions import Fraction as Q
from math import isqrt

from mobius_small_valence import rational_sine_upper


def square_root_lower(value):
    base = 10**7
    return Q(isqrt(base**2 * value.numerator // value.denominator), base)


def quotient_lower(numerator, low_divisor, high_divisor):
    if numerator >= 0:
        return numerator / high_divisor
    if low_divisor > 0:
        return numerator / low_divisor
    return None


def phase_real_lower(m, q, left, right, low, high):
    """Lower bound on Re(e), or None if the box is excluded."""
    if low > (m - 1) * (1 + right):
        return None
    real_lower = -high
    unit_numerator = low**2 / (m - 1) + (m - 1) * (left**2 - 1)
    unit_limit = quotient_lower(unit_numerator, 2*left, 2*right)
    if unit_limit is not None:
        real_lower = max(real_lower, unit_limit)
    if q is not None:
        upper_w = (m - 1) * q * (1 - left**2) / (1 - q*right)
        if low > upper_w:
            return None
        num = (1/q**2 - right**2) * low**2/(m - 1) - (m - 1) * (1 - left**2)**2
        valence_limit = quotient_lower(num, 2*left*(1 - right**2), 2*right*(1 - left**2))
        if valence_limit is not None:
            real_lower = max(real_lower, valence_limit)
    if real_lower > high:
        return None
    return real_lower


def phase_norm_square_lower(left, right, low, real_lower, slope_low, slope_high):
    cross_factor = right * slope_high if real_lower < 0 else left * slope_low
    return max(Q(0), left**2 + slope_low**2 * low**2 + 2*cross_factor*real_lower)


def excludes_or_covers(m, q, alpha, slopes, left, right, low, high):
    real_lower = phase_real_lower(m, q, left, right, low, high)
    if real_lower is None:
        return True

    first_factor, second_factor = (phase_norm_square_lower(left, right, low, real_lower, lo, hi)
                                   for lo, hi in slopes)
    third_norm = square_root_lower(first_factor * second_factor)
    second_norm = square_root_lower(phase_norm_square_lower(left, right, low, real_lower, Q(1, 2), Q(1, 2)))
    fourth_allowance = Q(10, 3) + Q(64, 21) * second_norm + third_norm
    return right**2 + right*high + alpha*high**2 <= fourth_allowance


def check_degree(m):
    alpha = Q(m - 2, 6 * (m - 1))
    q = rational_sine_upper(3, m) if m > 6 else None
    disc = 1 - 4 * alpha
    lower_root = square_root_lower(disc)
    upper_root = min(Q(1), lower_root + Q(1, 10**7))
    assert lower_root**2 <= disc <= upper_root**2
    slopes = (((1 - upper_root) / 2, (1 - lower_root) / 2),
              ((1 + lower_root) / 2, (1 + upper_root) / 2))
    pending = [(Q(0), Q(1), Q(0), Q(min(10, 2*(m - 1))), 0)]
    leaves = 0
    while pending:
        left, right, low, high, depth = pending.pop()
        if excludes_or_covers(m, q, alpha, slopes, left, right, low, high):
            leaves += 1
            continue
        assert depth < 30, (m, left, right, low, high)
        if 10 * (right - left) >= high - low:
            mid = (left + right) / 2
            pending.append((left, mid, low, high, depth + 1))
            pending.append((mid, right, low, high, depth + 1))
        else:
            mid = (low + high) / 2
            pending.append((left, right, low, mid, depth + 1))
            pending.append((left, right, mid, high, depth + 1))
    return leaves


if __name__ == "__main__":
    total = 0
    for m in range(2, 24):
        leaves = check_degree(m)
        total += leaves
        print(m, leaves, flush=True)
    print(f"Verified {total} rational box leaves across 22 degrees")
