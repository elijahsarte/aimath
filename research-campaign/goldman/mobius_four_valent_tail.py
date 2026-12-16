"""OpenAI Codex. Whole-domain phase certificates for four-valent Möbius powers."""

from fractions import Fraction as Q
from math import prod

from cayley_valence import sturm, variation
from mobius_small_valence import rational_sine_upper
from mobius_trivalent_finite import phase_norm_square_lower, phase_real_lower, square_root_lower


def cover(probe, cap):
    leaves, max_depth = 0, 0
    pending = [(Q(0), Q(1), Q(0), Q(cap), 0)]
    while pending:
        left, right, low, high, depth = pending.pop()
        if probe(left, right, low, high):
            leaves += 1
            max_depth = max(max_depth, depth)
            continue
        assert depth < 30, (left, right, low, high)
        if 14 * (right - left) >= high - low:
            middle = (left + right) / 2
            pending.append((left, middle, low, high, depth + 1))
            pending.append((middle, right, low, high, depth + 1))
        else:
            middle = (low + high) / 2
            pending.append((left, right, low, middle, depth + 1))
            pending.append((left, right, middle, high, depth + 1))
    return leaves, max_depth


def phase_allowance(second, third, fourth):
    return 8 + Q(35, 4) * second + Q(40, 9) * third + fourth


def absolute_lower(low, high):
    assert low <= high
    return max(Q(0), low, -high)


def large_box(left, right, low, high):
    q, scale = Q(2, 5), Q(88, 7)
    if low > scale * (1 - left**2) / (1 - q * right):
        return True
    a_low, a_high = Q(30, 31) / 6, Q(1, 6)
    k_low, k_high = Q(30 * 29, 24 * 31**2), Q(1, 24)
    second = absolute_lower(left - high/2, right - low/2)
    third = absolute_lower(left**2 - right*high + a_low*low**2,
                           right**2 - left*low + a_high*high**2)
    fourth = absolute_lower(left**3 - Q(3, 2)*right**2*high + 3*a_low*left*low**2 - k_high*high**3,
                            right**3 - Q(3, 2)*left**2*low + 3*a_high*right*high**2 - k_low*low**3)
    upper = right**3 + Q(3, 2)*right**2*high + 3*a_high*right*high**2 + k_high*high**3
    return upper <= phase_allowance(second, third, fourth)


def isolate_slopes(poly):
    """Enclose the nonnegative slopes, padding the forced zeros."""
    degree = len(poly) - 1
    result = []
    while poly[0] == 0:
        result.append((Q(0), Q(0)))
        poly = poly[1:]
    sequence = sturm(poly)
    assert len(sequence[-1]) == 1
    end = Q(degree + 1)
    lower, upper = variation(sequence, Q(0)), variation(sequence, end)
    assert lower - upper == len(poly) - 1
    pending = [(Q(0), end, lower, upper)]
    while pending:
        lo, hi, vlo, vhi = pending.pop()
        if vlo == vhi:
            continue
        if vlo - vhi == 1 and hi - lo <= Q(1, 10**6):
            result.append((lo, hi))
            continue
        middle = (lo + hi) / 2
        v_middle = variation(sequence, middle)
        pending.append((lo, middle, vlo, v_middle))
        pending.append((middle, hi, v_middle, vhi))
    assert len(result) == degree
    return result


def finite_degree(m):
    alpha = Q(m - 2, 6 * (m - 1))
    kappa = Q((m - 2) * (m - 3), 24 * (m - 1)**2)
    q = rational_sine_upper(4, m) if m > 8 else None
    sqrt_lo = square_root_lower(1 - 4*alpha)
    sqrt_hi = min(Q(1), sqrt_lo + Q(1, 10**7))
    assert sqrt_lo**2 <= 1 - 4*alpha <= sqrt_hi**2
    slopes_two = [(Q(1, 2), Q(1, 2))]
    slopes_three = [((1-sqrt_hi)/2, (1-sqrt_lo)/2), ((1+sqrt_lo)/2, (1+sqrt_hi)/2)]
    slopes_four = isolate_slopes([-kappa, 3*alpha, -Q(3, 2), Q(1)])

    def probe(left, right, low, high):
        real_lower = phase_real_lower(m, q, left, right, low, high)
        if real_lower is None:
            return True

        def bound(slopes):
            factors = (phase_norm_square_lower(left, right, low, real_lower, lo, hi) for lo, hi in slopes)
            return square_root_lower(prod(factors))

        upper = right**3 + Q(3, 2)*right**2*high + 3*alpha*right*high**2 + kappa*high**3
        return upper <= phase_allowance(bound(slopes_two), bound(slopes_three), bound(slopes_four))

    return cover(probe, min(14, 2*(m - 1)))


if __name__ == "__main__":
    assert 4 * Q(22, 7) / 32 < Q(2, 5)
    print("All m ≥ 32", *cover(large_box, 14), flush=True)
    leaves, depth = 0, 0
    for m in range(2, 32):
        local_leaves, local_depth = finite_degree(m)
        leaves += local_leaves
        depth = max(depth, local_depth)
        print(m, local_leaves, local_depth, flush=True)
    print(f"Verified {leaves} finite-degree leaves, depth ≤ {depth}")
