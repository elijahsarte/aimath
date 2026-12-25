"""Decode a pooled capacity rate from a single late integer observation."""

from fractions import Fraction

from star_pooling_checks import table


def decode(score, batch, horizon):
    """Return the unique compatible rate with denominator at most horizon."""
    if score < 0 or horizon < 1 or batch <= (horizon - 1)**2:
        raise ValueError("need a nonnegative score and a sufficiently late batch")
    for q in range(1, horizon + 1):
        u = (score*q + batch - 1)//batch
        if u*batch//q == score:
            return Fraction(u, q)
    raise ValueError("no compatible rate")


def check():
    rational = optimized = 0
    for h in range(1, 33):
        rates = sorted({Fraction(u, q) for q in range(1, h+1) for u in range(q+1)})
        square = (h-1)**2
        for j in range(square+1, square+2*h+2):
            scores = [a*j//1 for a in rates]
            assert all(x < y for x, y in zip(scores, scores[1:]))
            assert [decode(x, j, h) for x in scores] == rates
            rational += len(scores)

    for r in (2, 4):
        for n in range(2, 2*r+4):
            h = min(n-1, (n*r+r)//(r+1), 2*r)+1
            t = (h-1)**2+1
            dp = table(n, r, 2*t, 2*n*t)
            for m in range(3):
                for s in range(2*n+1):
                    slope = decode(dp[m*t][s*t], t, h)
                    for j in range(t+1):
                        assert dp[m*j][s*j] == slope*j//1
                        optimized += 1

        for p in range(2, 2*r+1):
            j = p*p
            a, b = (table(n, r, j, j) for n in (p, p+1))
            assert a[j][j] == b[j][j] == p*(p-1)
            assert a[p+1][p+1] < b[p+1][p+1]
    print(f"{rational:,} rational decodings, {optimized:,} DP scores")


if __name__ == "__main__":
    check()
