"""Least positive clique rank, checked against exact score bitsets."""


def saturation_rank(n):
    """First positive rank q with n-1 <= 2 * 2**q."""
    if n < 2:
        raise ValueError("expected n >= 2")
    return max(1, (n - 2).bit_length() - 1)


def minimum_rank(n, m, b, slots):
    """Return None if no positive rank can achieve the requested score."""
    hi = saturation_rank(n)
    if min(m, b, slots) < 0:
        raise ValueError("budgets and score must be nonnegative")
    if not b:
        return 1
    if b > (n - 1) * min(m, slots - b):
        return None
    a, c = divmod(slots - b, m)
    lo = 1
    while lo < hi:
        q = (lo + hi) // 2
        r = 1 << q
        p = min(n - 1, (n + 1) * r // (r + 1))
        small = min(p, r * (a + 1)) if a else 0
        large = min(p, r * (a + 2))
        if b <= small * (m - c) + large * c:
            hi = q
        else:
            lo = q + 1
    return lo


def score_masks(n, q, rows, slots):
    """Bit b records a reachable score b. Allow unused rows and slots."""
    r = 1 << q
    legal = [(w, v) for w in range(2, n + 1) for v in range(1, w)
             if (v - 1) * (r + 1) < w * r]
    table = [[1] * (slots + 1)]
    for _ in range(rows):
        prev = table[-1]
        cur = prev.copy()
        for w, v in legal:
            for s in range(w, slots + 1):
                cur[s] |= prev[s - w] << v
        table.append(cur)
    return table


def check():
    cases = 0
    for n in range(2, 38):
        top = saturation_rank(n)
        tables = [score_masks(n, q, 4, 3 * n) for q in range(1, top + 2)]
        assert tables[-1] == tables[-2]
        if top > 1:
            assert not tables[-3][1][n] & (1 << (n - 1))
        for m in range(5):
            for s in range(3 * n + 1):
                masks = [t[m][s] for t in tables]
                assert all(x & y == x for x, y in zip(masks, masks[1:]))
                for b in range(s + 2):
                    want = next((q for q, mask in enumerate(masks, 1)
                                 if mask & (1 << b)), None)
                    got = minimum_rank(n, m, b, s)
                    assert got == want, (n, m, b, s, got, want)
                    cases += 1
    print(f"Verified {cases:,} minimum ranks including infeasible queries")


if __name__ == "__main__":
    check()
