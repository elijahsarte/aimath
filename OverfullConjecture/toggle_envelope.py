"""Exact subset separation for the two odd-shore scalar inequalities."""


def witness(j, cut, w, b):
    """Return (violated bound, inside count, outside count), or None."""
    for i in range(max(0, 4 - b), min(w, 4) + 1):
        for d in (4 - i, b):
            for a in (i, w):
                if a + d + 2*j - 2 + 2*a*d < (a + d - 2)*cut:
                    return "general", a, d
            a = max(i, min(w, cut - d))
            if 2*j + a*a + 2*a*d - a - d < (2*a + d - 3)*cut:
                return "shore", a, d
    return None


def cap(j, w, b):
    """Greatest allowed C, -1 for infeasibility, None for no subsets."""
    if w + b < 4:
        return None
    lo, hi = -1, j + 6  # every four-toggle general bound gives C <= j+5
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if witness(j, mid, w, b):
            hi = mid
        else:
            lo = mid
    return lo


def exhaustive(j, w, b):
    # Divide the two original deficiency comparisons separately.
    bounds = {}
    for a in range(w + 1):
        for d in range(b + 1):
            r = a + d
            if r >= 4:
                bounds["general", a, d] = (2*r + 2*j - 2 - r + 2*a*d) // (r - 2)
                bounds["shore", a, d] = (2*j + a*a - r + 2*a*d) // (r + a - 3)
    return bounds


if __name__ == "__main__":
    count = 0
    for j in range(2, 36):
        for w in range(16):
            for b in range(16):
                bounds = exhaustive(j, w, b)
                expected = max(-1, min(bounds.values())) if bounds else None
                assert cap(j, w, b) == expected, (j, w, b)
                for cut in range(j + 8):
                    bad = witness(j, cut, w, b)
                    assert (bad is None) == (expected is None or cut <= expected)
                    if bad:
                        assert bounds[bad] < cut
                    count += 1
    print(f"Verified {count:,} decisions and all returned witnesses.")
