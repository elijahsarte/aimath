"""Test the first segment directly against legal row widths."""

from math import gcd

from star_pooling_checks import table


def check():
    cases = periods = sharp = 0
    for n in range(2, 17):
        for r in (2, 4, 8):
            # With one spare slot a score v requires width v+1.
            g = max(v for v in range(1, n) if (v-1)*(r+1) < (v+1)*r)
            q = g+1
            dp = table(n, r, 6*q, 6*q*q)
            for m in range(4):
                for s in range(q*m+1):
                    scores = [dp[m*j][s*j] for j in range(2*q+1)]
                    assert scores == [g*s*j//q for j in range(2*q+1)], (n, r, m, s)
                    cases += len(scores)
                    actual = [t for t in range(1, q+1)
                              if all(scores[j+t] == scores[j]+scores[t]
                                     for j in range(q+1))]
                    step = q//gcd(q, s)
                    assert actual == list(range(step, q+1, step)), (n, r, m, s)
                    periods += q
                    if s % q == 1:
                        for j in range(1, q+1):
                            assert scores[j] == scores[1]*j+j-1
                            sharp += 1
    print(f"{cases:,} capacities, {periods:,} period tests, {sharp:,} sharp losses")


if __name__ == "__main__":
    check()
