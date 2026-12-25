"""Recover pooled scores and compare different plans using only short DP prefixes."""

from fractions import Fraction
from itertools import product

from star_pooling_checks import table


def recover(samples):
    """Return the smallest maximizing batch size and its exact score per copy."""
    t = max(range(1, len(samples)), key=lambda j: Fraction(samples[j], j))
    return t, Fraction(samples[t], t)


def check():
    profiles = {}
    tests = sharp = 0
    for r in (2, 4, 8):
        p = 2*r
        for n in sorted({2, 5, p, p+1, p+4, 2*p+3}):
            bound = min(n-1, (n*r+r)//(r+1), p)+1
            end = 2*bound+1
            dp = table(n, r, 2*end, 2*n*end)
            for m, s in product(range(3), range(2*n+1)):
                values = tuple(dp[m*j][s*j] for j in range(end+1))
                t, slope = recover(values[:bound+1])
                assert t == slope.denominator
                assert all(v == (slope*j)//1 for j, v in enumerate(values))
                tests += len(values)
                profiles[bound, values[:bound+1]] = slope
            if n == p:
                smaller = [dp[j][p*j] for j in range(2*p+1)]
            if n == p+1:
                for j, v in enumerate(smaller):
                    assert dp[j][p*j] == v+j//(p+1)
                    sharp += 1

    # Extend only the right profile to the left horizon using its recovered rate.
    for ((_, left), a), (_, b) in product(profiles.items(), repeat=2):
        assert (a <= b) == all(v <= (b*j)//1 for j, v in enumerate(left))
    print(f"{tests:,} scores, {len(profiles)**2:,} comparisons, {sharp} sharpness checks")


if __name__ == "__main__":
    check()
