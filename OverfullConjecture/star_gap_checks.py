"""Exact permanent leads for two pooled budgets, checked against legal rows."""

from itertools import combinations, product

from star_pooling_checks import rate, table


def last_miss(u, q, v, d, lead):
    """Largest j >= 0 with floor(uj/q) - floor(vj/d) < lead."""
    delta = u*d - v*q
    if min(q, d, lead, delta) <= 0 or min(u, v) < 0:
        raise ValueError("need nonnegative rates in strictly descending order and positive lead")
    last = 0
    for i in range(q):
        cap = d*(u*i % q + q*(lead-1)) // delta
        if cap >= i:
            last = max(last, cap - (cap-i) % q)
    return last


def check():
    arithmetic = budgets = 0
    for q, d, u, v in product(range(1, 10), range(1, 10), range(13), range(10)):
        delta = u*d - v*q
        if delta <= 0:
            continue
        for lead in (1, 2, 5):
            # Independent stopping bound: the unrounded difference reaches lead.
            end = (lead*q*d + delta-1)//delta
            expected = max(j for j in range(end) if u*j//q - v*j//d < lead)
            assert last_miss(u, q, v, d, lead) == expected, (u, q, v, d, lead)
            if delta == 1:
                assert expected == d*(q*lead-1)
            arithmetic += 1

    for n, r in product(range(3, 10), (2, 4)):
        size = 60
        dp = table(n, r, 2*size, n*size)
        cases = sorted((rate(n, r, m, s), m, s)
                       for m, s in product((1, 2), range(n+1)))
        for (low, a, b), (high, m, s) in combinations(cases, 2):
            if high == low:
                continue
            u, q = high.as_integer_ratio()
            v, d = low.as_integer_ratio()
            gaps = [dp[m*j][s*j] - dp[a*j][b*j] for j in range(size+1)]
            for lead in (1, 2):
                last = last_miss(u, q, v, d, lead)
                assert last + q <= size, (n, r, high, low, last)
                assert max(j for j, gap in enumerate(gaps) if gap < lead) == last
                budgets += 1
    print(f"{arithmetic:,} arithmetic and {budgets:,} legal-row thresholds passed")


if __name__ == "__main__":
    check()

