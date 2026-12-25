"""Minimum ranked clique rows, checked by independent unbounded knapsack."""

from collections import Counter
from star_minimum_plan_checks import minimum_plan


def minimum_rows(n, r, b, slots):
    """Return the minimum count or None for an unreachable score."""
    if n < 2 or r < 1 or min(b, slots) < 0:
        raise ValueError("expected n >= 2, r >= 1 and nonnegative budgets")
    if b > slots:
        return None
    p = min(n - 1, (n*r + r)//(r + 1))
    count = (b + p - 1)//p

    def gain(a):
        return min(p, r*(a + 1)) if a else 0

    for a in (0, 1, max(0, p//r - 1)):
        g = gain(a)
        t = gain(a + 1) - g
        h = g - t*a
        need = b - t*(slots - b)
        if need > 0:
            if not h:
                return None
            count = max(count, (need + h - 1)//h)
    return count


def check():
    cases = witnesses = 0
    for n in range(2, 26):
        for r in (1, 2, 3, 4, 5, 8, 16, 32):
            limit = 4*n
            legal = [(v, w) for w in range(2, n+1) for v in range(1, w)
                     if (v-1)*(r+1) < w*r]
            # dp[s][b] permits unused slots. Each transition removes one
            # positive row of any legal width, with no fixed row cap.
            inf = limit + 2
            dp = []
            for s in range(limit + 1):
                row = [0] + [inf]*(limit + 1)
                for v, w in legal:
                    if w <= s:
                        for b in range(v, s+1):
                            row[b] = min(row[b], 1 + dp[s-w][b-v])
                dp.append(row)
                for b in range(s+2):
                    m = minimum_rows(n, r, b, s)
                    assert m == (None if row[b] == inf else row[b]), (n, r, b, s)
                    cases += 1
                    if m is None or s % n:
                        continue
                    used, plan = minimum_plan(n, r, m, b)
                    assert used <= s and len(plan) == m
                    assert sum(v for v, _ in plan) == b
                    loads = Counter()
                    for v, vertices in plan:
                        assert (v, len(vertices)) in legal
                        assert len(set(vertices)) == len(vertices)
                        loads.update(vertices)
                    assert max(loads.values(), default=0) <= s//n
                    witnesses += 1
    print(f"Verified {cases:,} row minima and {witnesses:,} uniform-load plans")


if __name__ == "__main__":
    check()
