"""Exact pairwise cross-Gram compatibility for the 28-edge lift.

For a row-class pair and one column class, the sum of products of their
aggregate column sums equals the sum of all pairwise row inner products in
that rectangle. Candidate vectors on the two orientations therefore induce
two finite sets that must intersect. This script computes those sets exactly
with integer bitsets. The condition is necessary, not sufficient.
"""

from collections import Counter

from collision import cross
from lift28 import check


def sign_sums(n):
    return tuple(range(-n, n + 1, 2))


def pair_inner_products(n, x, y):
    """All dot products of two ±1 vectors of length n with sums x and y."""
    assert x in sign_sums(n) and y in sign_sums(n)
    p, q = (n + x) // 2, (n + y) // 2
    lo = max(0, p + q - n)
    hi = min(p, q)
    return frozenset(n - 2 * p - 2 * q + 4 * c for c in range(lo, hi + 1))


def support_bitset_sum(support, multiplicity):
    """Return (offset, mask) encoding the exact repeated Minkowski sum.

    Bit k represents the integer `offset + k`. The repeated-sum interval is
    bounded before constructing the bitset, so this stays small for order 23.
    """
    support = tuple(sorted(set(support)))
    if multiplicity == 0:
        return 0, 1
    if not support:
        return 0, 0
    lo = support[0]
    shifts = tuple(v - lo for v in support)
    mask = 1
    for _ in range(multiplicity):
        nxt = 0
        for shift in shifts:
            nxt |= mask << shift
        mask = nxt
    return multiplicity * lo, mask


def bitset_intersects(a, b):
    off_a, mask_a = a
    off_b, mask_b = b
    if not mask_a or not mask_b:
        return False
    common = min(off_a, off_b)
    return bool((mask_a << (off_a - common)) & (mask_b << (off_b - common)))


def bitset_values(encoded):
    offset, mask = encoded
    values = []
    while mask:
        low = mask & -mask
        values.append(offset + low.bit_length() - 1)
        mask ^= low
    return tuple(values)


def _brute_sign_sums(n, x):
    from itertools import product
    return tuple(signs for signs in product((-1, 1), repeat=n) if sum(signs) == x)


def verify_small_formulas():
    """Brute-force both the pair-inner-product formula and bitset sums."""
    from itertools import combinations

    for n in range(7):
        vectors = {x: _brute_sign_sums(n, x) for x in sign_sums(n)}
        for x in sign_sums(n):
            for y in sign_sums(n):
                brute = frozenset(sum(a * b for a, b in zip(u, v))
                                  for u in vectors[x] for v in vectors[y])
                assert pair_inner_products(n, x, y) == brute, (n, x, y)

    universe = (-2, -1, 0, 1, 2)
    for size in range(1, len(universe) + 1):
        for values in combinations(universe, size):
            for multiplicity in range(5):
                encoded = support_bitset_sum(values, multiplicity)
                fast = frozenset(bitset_values(encoded))
                slow = {0}
                for _ in range(multiplicity):
                    slow = {a + b for a in slow for b in values}
                assert fast == slow, (values, multiplicity, fast, slow)
    assert support_bitset_sum((), 0) == (0, 1)
    assert support_bitset_sum((), 1) == (0, 0)


def coordinate_support(options, coordinate, class_size):
    vals = frozenset(v[coordinate] for v in options)
    assert vals and all(x in sign_sums(class_size) for x in vals)
    return vals


def obstruction_for_block(a, b, col_options, row_options, i, ip, j):
    n = b[1][j]
    rows_i, rows_ip = a[1][i], a[1][ip]
    if i == ip:
        col_support = {v[i] * v[i] for v in col_options[j]}
        col_domain = support_bitset_sum(col_support, n)
        xset = coordinate_support(row_options[i], j, n)
        pair_products = set()
        for x in xset:
            for y in xset:
                pair_products.update(pair_inner_products(n, x, y))
        doubled = {2 * v for v in pair_products}
        row_domain = support_bitset_sum(doubled, rows_i * (rows_i - 1) // 2)
        row_domain = (row_domain[0] + rows_i * n, row_domain[1])
    else:
        col_support = {v[i] * v[ip] for v in col_options[j]}
        col_domain = support_bitset_sum(col_support, n)
        xset = coordinate_support(row_options[i], j, n)
        yset = coordinate_support(row_options[ip], j, n)
        pair_products = set()
        for x in xset:
            for y in yset:
                pair_products.update(pair_inner_products(n, x, y))
        row_domain = support_bitset_sum(pair_products, rows_i * rows_ip)
    return col_domain, row_domain


def audit_pair(a, b):
    col_options = check(a, b)
    row_options = check(b, a)
    if not col_options or not row_options:
        return (), 0
    assert len(col_options) == len(b[1])
    assert len(row_options) == len(a[1])
    obstructions = []
    checks = 0
    for i in range(len(a[1])):
        for ip in range(i, len(a[1])):
            for j in range(len(b[1])):
                checks += 1
                col_domain, row_domain = obstruction_for_block(
                    a, b, col_options, row_options, i, ip, j)
                if not bitset_intersects(col_domain, row_domain):
                    obstructions.append((i, ip, j, col_domain, row_domain))
                    return tuple(obstructions), checks
    return (), checks


def main():
    verify_small_formulas()
    pairs = 0
    survivors = 0
    exclusions = []
    total_checks = 0
    for index, (a, b) in enumerate(cross()):
        pairs += 1
        obstruction, checks = audit_pair(a, b)
        total_checks += checks
        if obstruction:
            survivors += 0
            i, ip, j, col_domain, row_domain = obstruction[0]
            exclusions.append(index)
            print({"pair": index, "excluded_by_empty_crossgram_sumset": (i, ip, j),
                   "column_sumset_size": len(bitset_values(col_domain)),
                   "row_sumset_size": len(bitset_values(row_domain))}, flush=True)
        else:
            survivors += 1
            print({"pair": index, "status": "necessary cross-Gram screen passes",
                   "blocks_checked": checks}, flush=True)
    assert pairs == 54
    print({"pairs": pairs, "survivors": survivors, "excluded": tuple(exclusions),
           "sumset_checks": total_checks,
           "scope": "Python-exact necessary condition; not a sign-matrix realization"},
          flush=True)


if __name__ == "__main__":
    main()
