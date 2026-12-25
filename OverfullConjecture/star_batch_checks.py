"""Compare arbitrary batch scores and sliding carry counts with legal-row DP."""

from itertools import product

from star_pooling_checks import rate, table


def check():
    batches = windows = 0
    examples = [(), (0,), (1,) * 12, *product(range(4), repeat=4)]
    for n, r in product(range(2, 14), (2, 4, 8)):
        limit = min(n, 2*r + 1)
        size = max(12, 5*limit)
        dp = table(n, r, 2*size, (n+2)*size)
        for m, s in product(range(3), range(n+3)):
            scores = [dp[m*j][s*j] for j in range(size+1)]
            f = rate(n, r, m, s)
            for scale in (1, 2):
                u, q = scale*f.numerator, scale*f.denominator
                for xs in examples:
                    bonus = scores[sum(xs)] - sum(scores[x] for x in xs)
                    assert bonus == sum(u*x % q for x in xs)//q, (n, r, m, s, xs)
                    batches += 1
                for t in range(q+1):
                    prefix = [0]
                    for j in range(size-t+1):
                        gain = scores[j+t] - scores[j] - scores[t]
                        assert gain in (0, 1)
                        prefix.append(prefix[-1] + gain)
                    for a in range(len(prefix)-q):
                        assert prefix[a+q]-prefix[a] == u*t % q, (n, r, m, s, a, t)
                        windows += 1
    print(f"{batches:,} batch lists and {windows:,} sliding windows passed")


if __name__ == "__main__":
    check()
