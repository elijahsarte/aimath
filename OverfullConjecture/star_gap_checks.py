"""Count representations of j-q and compare with exact pooled score gaps."""

from math import gcd

from star_pooling_checks import table


def gaps(q, d, end):
    """Each representation j = q + a*d + b*q contributes one point."""
    counts = [0]*(end+1)
    for start in range(q, end+1, q):
        for j in range(start, end+1, d):
            counts[j] += 1
    return counts


def check():
    rational = optimized = 0
    for q in range(1, 25):
        for d in range(1, 25):
            if gcd(q, d) != 1:
                continue
            # Choose positive numerators even when q = 1.
            u = pow(d, -1, q) + q
            v = (u*d-1)//q
            end = 6*q*d + q
            counts = gaps(q, d, end)
            assert counts == [u*j//q - v*j//d for j in range(end+1)]
            for t in range(5):
                assert counts.index(t+1) == q + q*d*t
                last = (q-1)*d + q*d*t
                assert counts[last] == t and min(counts[last+1:]) > t
            rational += len(counts)

    for r in (2, 4):
        for d in range(2, 2*r+1):
            q = d+1
            end = 3*q*d + q
            small = table(d, r, end, end)
            large = table(q, r, end, end)
            assert gaps(q, d, end) == [large[j][j] - small[j][j] for j in range(end+1)]
            optimized += end+1
    print(f"{rational:,} rational gaps, {optimized:,} row-DP gaps")


if __name__ == "__main__":
    check()
