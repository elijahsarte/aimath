"""Check exact pooling rates against row-by-row optimization."""

from fractions import Fraction


def rate(n, r, m, s):
    """Exact score per copy before rounding, for positive rank."""
    if n < 2 or r < 2 or min(m, s) < 0:
        raise ValueError("invalid clique or budgets")
    p = min(n - 1, (n*r + r)//(r + 1))

    def gain(a):
        return min(p, r*(a + 1)) if a else 0

    best = Fraction(min(s, p*m))
    for a in (0, 1, max(0, p//r - 1)):
        t = gain(a + 1) - gain(a)
        best = min(best, Fraction((gain(a) - t*a)*m + t*s, t + 1))
    return best


def table(n, r, rows, slots):
    # For each width keep its largest legal score. Either skip the
    # next row or spend its full width against the remaining budget.
    choices = [(w, max(v for v in range(1, w) if (v-1)*(r+1) < w*r))
               for w in range(2, n+1)]
    dp = [[0]*(slots+1)]
    for _ in range(rows):
        prev = dp[-1]
        dp.append([max([prev[s]] + [v + prev[s-w] for w, v in choices if w <= s])
                   for s in range(slots+1)])
    return dp


def check_periods():
    """Test every shift through two periods against unrounded DP inputs."""
    tests = failures = 0
    for n in range(2, 15):
        for r in (2, 4, 8):
            limit = min(n, 2*r + 1)
            dp = table(n, r, 6*limit, 3*n*limit)
            for m in (1, 2):
                for s in range(n+1):
                    q = rate(n, r, m, s).denominator
                    values = [dp[m*j][s*j] for j in range(3*q)]
                    for d in range(1, 2*q+1):
                        defects = [values[j+d] - values[j] - values[d]
                                   for j in range(q)]
                        assert (not any(defects)) == (d % q == 0), (n, r, m, s, d)
                        # Complement d to a multiple of q. Nonintegral
                        # fractional parts must then sum to exactly one.
                        assert defects[-d % q] == int(d % q != 0)
                        tests += 1
                        failures += int(any(defects))
    print(f"{tests:,} shifts checked, {failures:,} nonperiods witnessed")


def check():
    cases = carries = 0
    for n in range(2, 21):
        for r in (2, 4, 8, 16):
            dp = table(n, r, 24, 12*n)
            for m in range(5):
                for s in range(2*n+1):
                    x = rate(n, r, m, s)
                    assert x.denominator <= min(n, 2*r + 1)
                    scores = [dp[m*j][s*j] for j in range(7)]
                    for j, score in enumerate(scores):
                        assert score == x.numerator*j//x.denominator, (n, r, m, s, j)
                        cases += 1
                        for i in range(1, j//2+1):
                            gain = score - scores[i] - scores[j-i]
                            assert gain in (0, 1)
                            carries += gain
    for r in (2, 4, 8):
        q = 2*r + 1
        n = q + 1
        dp = table(n, r, 2*q, n*q)
        assert rate(n, r, 2, n) == q - Fraction(1, q)
        for j in range(1, q+1):
            assert dp[2*j][n*j] == q*j - 1
    print(f"{cases:,} capacities checked, {carries:,} strict pooling gains")


if __name__ == "__main__":
    check()
    check_periods()
