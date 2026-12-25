"""Compare positive-rank clique capacity with exhaustive row-width DP."""


def capacity(n, r, rows, slots, *, compressed=True):
    """Use r = 2**rank. Only slope changes matter in the minimum."""
    peak = min(n - 1, (n*r + r)//(r + 1))

    def gain(e):
        return min(peak, r*(e + 1)) if e else 0

    # The first saturated positive allowance is ceil(peak/r) - 1,
    # clamped to one. Interior segments all have the same intercept.
    last = max(1, (peak + r - 1)//r - 1)
    indices = {0, 1, last - 1} if compressed else range(peak + 1)
    best = min(slots, peak*rows)
    for a in indices:
        g = gain(a)
        slope = gain(a + 1) - g
        best = min(best, ((g - slope*a)*rows + slope*slots)//(slope + 1))
    return best


def check():
    cases = 0
    for rank in range(1, 7):
        r = 2**rank
        for n in range(2, 42):
            # Enumerate permitted values directly from the CliquePlan rule.
            values = [max([0] + [v for v in range(1, w)
                                 if (v - 1)*(r + 1) < w*r])
                      for w in range(n + 1)]
            dp = [0]*(6*n + 3)
            for rows in range(7):
                for slots, expected in enumerate(dp):
                    args = n, r, rows, slots
                    assert capacity(*args, compressed=False) == expected, args
                    assert capacity(*args) == expected, args
                    cases += 1
                if rows < 6:
                    dp = [max(dp[s-w] + values[w] for w in range(min(s, n) + 1))
                          for s in range(len(dp))]
    print(f"Verified {cases:,} positive-rank clique capacities")


if __name__ == "__main__":
    check()
