"""Invert the three clique bounds and construct minimum-incidence rows."""


def minimum_plan(n, r, m, b):
    """Return (minimum slots, [(score, vertices), ...]) or None if impossible."""
    assert n >= 2 and r >= 1 and m >= 0 and b >= 0
    p = min(n - 1, (n*r + r)//(r + 1))
    if b > p*m:
        return None

    def gain(e):
        return min(p, r*(e + 1)) if e else 0

    slots = b
    for a in (0, 1, max(0, p//r - 1)):
        g = gain(a)
        t = gain(a + 1) - g
        if t:
            need = (t + 1)*b - (g - t*a)*m
            slots = max(slots, (need + t - 1)//t)

    a, c = divmod(slots - b, m or 1)
    rows = []
    remaining = b
    start = 0
    for i in range(m):
        if not remaining:
            break
        e = a + (i < c)
        v = min(remaining, gain(e))
        width = min(n, v + e)
        rows.append((v, tuple(j % n for j in range(start, start + width))))
        remaining -= v
        start += width
    assert remaining == 0 and start == slots
    return slots, rows


def check():
    from collections import Counter

    cases = 0
    for n in range(2, 33):
        for r in (1, 2, 3, 4, 5, 8, 16, 32):
            costs = [0] + [w for v in range(1, n)
                           if (w := max(v + 1, (v - 1)*(r + 1)//r + 1)) <= n]
            dp = [0]
            for m in range(8):
                assert minimum_plan(n, r, m, len(dp)) is None
                for b, expected in enumerate(dp):
                    slots, rows = minimum_plan(n, r, m, b)
                    assert slots == expected and len(rows) <= m
                    assert sum(v for v, _ in rows) == b
                    loads = Counter()
                    for v, vertices in rows:
                        w = len(vertices)
                        assert v < w == len(set(vertices))
                        assert (v - 1)*(r + 1) < w*r
                        loads.update(vertices)
                    assert max(loads.values(), default=0) == (slots + n - 1)//n
                    cases += 1
                if m < 7:
                    dp = [min(dp[b-v] + costs[v] for v in range(
                        max(0, b-len(dp)+1), min(b+1, len(costs))))
                        for b in range(len(dp) + len(costs) - 1)]
    print(f"Verified {cases:,} minimum-slot plans")


if __name__ == "__main__":
    check()
