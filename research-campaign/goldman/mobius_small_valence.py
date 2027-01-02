"""OpenAI Codex. Whole-interval certificates for intermediate Möbius degrees."""

from fractions import Fraction as Q
from math import comb, factorial

from cayley_positive import mul
from cayley_valence import eval_poly, sturm, trim, variation


def powers(poly, highest):
    output = [[Q(1)]]
    for _ in range(highest):
        output.append(mul(output[-1], poly))
    return output


def rational_sine_upper(p, m):
    x = Q(355 * p, 113 * m)
    assert 0 < x < Q(157, 100)
    upper = sum((-1)**i * x**(2*i + 1) / factorial(2*i + 1) for i in range(5))
    rounded = -(-upper * 100000 // 1)
    assert 0 < rounded < 100000
    return Q(rounded, 100000)


def numerator(m, n, one_minus_x, pole):
    top = min(m, n)
    out = [Q(0)] * (2 * top + 1)
    for j in range(top + 1):
        factor = comb(m, j) * comb(n - j + m - 1, m - 1)
        for k, entry in enumerate(mul(one_minus_x[j], pole[top - j])):
            out[k] += factor * entry
    return trim(out)


def positive_on_unit(poly):
    """Certify strict positivity via Bernstein signs or exact Sturm roots."""
    degree = len(poly) - 1
    if all(sum(poly[j] * comb(i, j) / comb(degree, j) for j in range(i + 1)) > 0
           for i in range(degree + 1)):
        return True
    if eval_poly(poly, Q(0)) <= 0 or eval_poly(poly, Q(1)) <= 0:
        return False
    sequence = sturm(poly)
    return variation(sequence, Q(0)) == variation(sequence, Q(1))


def check_degree(p, m):
    q = rational_sine_upper(p, m)
    one_minus_x = powers([Q(1), Q(-1)], m)
    pole = powers([Q(0), Q(1), -q**2], m)
    tail_start = -(-Q(2 * p + 1, 1 - q) // 1)
    assert (1 - q) * (tail_start + 1) >= 2 * p + 1
    checked = 0
    prev = numerator(m, p, one_minus_x, pole)
    for n in range(p, tail_start):
        current = numerator(m, n + 1, one_minus_x, pole)
        if n < m:
            left = mul(prev, [Q(1), -q**2])
            right = current
        else:
            left = prev
            right = [Q(0), *current]
        gap = [Q(0)] * max(len(left), len(right))
        for i, entry in enumerate(left):
            gap[i] += (n + p) * entry
        for i, entry in enumerate(right):
            gap[i] -= (n + 1 - p) * q * entry
        gap = trim(gap)
        assert positive_on_unit(gap), (p, m, n, q, gap)
        prev = current
        checked += 1
    return q, checked


if __name__ == "__main__":
    total = 0
    for p, last_m in ((2, 9), (3, 11), (4, 15), (5, 19)):
        for m in range(2 * p + 1, last_m + 1):
            q, count = check_degree(p, m)
            print(p, m, q, count, flush=True)
            total += count
    print(f"Certified {total} coefficient intervals")
