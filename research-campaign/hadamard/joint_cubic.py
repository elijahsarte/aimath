"""OpenAI Codex. Exact third moments and global second moments at 28 edges."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from collision import cross
from joint_crossgram import (
    bitset_intersects, bitset_values, obstruction_for_block, pair_inner_products,
    support_bitset_sum, verify_small_formulas,
)
from lift28 import check


@lru_cache(None)
def triple_products(n, x, y, z):
    """The product of the first two sign vectors is classified by its sum."""
    return frozenset(t for d in pair_inner_products(n, x, y)
                     for t in pair_inner_products(n, d, z))


@lru_cache(None)
def reverse_domain(n, margins, count):
    support = {value for x, y, z in product(*margins)
               for value in triple_products(n, x, y, z)}
    return support_bitset_sum(support, count)


def audit_formulas():
    verify_small_formulas()
    for n in range(6):
        signs = list(product((-1, 1), repeat=n))
        grouped = {}
        for x, y, z in product(signs, repeat=3):
            key = (sum(x), sum(y), sum(z))
            grouped.setdefault(key, set()).add(sum(a*b*c for a, b, c in zip(x, y, z)))
        assert len(grouped) == (n + 1)**3
        for key, values in grouped.items():
            assert values == triple_products(n, *key)


def moments(a, b, cols, rows):
    _, sizes, links = a
    widths = b[1]
    assert len(cols) == len(widths) and len(rows) == len(sizes)
    assert all(cols) and all(rows)
    metrics = Counter()
    for j, n in enumerate(widths):
        margins = [tuple(sorted({row[j] for row in options})) for options in rows]
        for i, h, k in combinations(range(len(sizes)), 3):
            forward = support_bitset_sum({v[i]*v[h]*v[k] for v in cols[j]}, n)
            reverse = reverse_domain(n, tuple(sorted((margins[i], margins[h], margins[k]))),
                                     sizes[i] * sizes[h] * sizes[k])
            metrics['cubic'] += 1
            if not bitset_intersects(forward, reverse):
                metrics['cubic_fail'] += 1
            if set(bitset_values(forward)).difference(bitset_values(reverse)):
                metrics['cubic_narrowed'] += 1
    assert metrics['cubic'] == comb(len(sizes), 3) * len(widths)
    for i, h in combinations_with_replacement(range(len(sizes)), 2):
        target = 4*links[i][h] - sizes[i]*sizes[h] + (24*sizes[i] if i == h else 0)
        domains = []
        for j in range(len(widths)):
            left, right = obstruction_for_block(a, b, cols, rows, i, h, j)
            domains.append(set(bitset_values(left)).intersection(bitset_values(right)))
        sums = {0}
        for domain in domains:
            sums = {x+y for x in sums for y in domain}
        metrics['global'] += 1
        if target not in sums:
            metrics['global_fail'] += 1
        else:
            # Count blocks where the global equation removes a possible value.
            for j, domain in enumerate(domains):
                if len(domain) == 1:
                    continue
                other = {0}
                for k, values in enumerate(domains):
                    if k != j:
                        other = {x+y for x in other for y in values}
                allowed = {x for x in domain if target-x in other}
                assert allowed
                metrics['global_narrowed'] += int(allowed != domain)
                metrics['global_removed'] += len(domain) - len(allowed)
    return metrics


def main():
    audit_formulas()
    results, rejected = Counter(), []
    for index, (a, b) in enumerate(cross()):
        cols, rows = check(a, b), check(b, a)
        both = moments(a, b, cols, rows) + moments(b, a, rows, cols)
        results.update(both)
        if both['cubic_fail'] or both['global_fail']:
            rejected.append(index)
        results['pairs'] += 1
    assert results['pairs'] == 54
    print(dict(results), 'rejected pairs', rejected)


if __name__ == '__main__':
    main()
