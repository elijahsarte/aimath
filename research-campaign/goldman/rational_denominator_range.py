"""OpenAI Codex. Exact checks for the sharp denominator-degree threshold."""

from fractions import Fraction as Q
from math import comb, factorial, prod


def weights(p, d, k, n):
    transfer = comb(n - k - 1, p - k) * comb(d + n - p - 1, n - k)
    goodman = Q(2*k*factorial(n + p), factorial(p + k)*factorial(p - k)
                * factorial(n - p - 1)*(n*n - k*k))
    return transfer, goodman


def check_threshold():
    entry_checks, degree_checks = 0, 0
    for p in range(1, 41):
        for d in range(p, 2*p + 2):
            threshold_weight = Q(2*factorial(2*p + 1), factorial(p + 2)*factorial(p))
            criterion = d <= 2*p and comb(d, p) <= threshold_weight
            endpoint_ratios = []
            for k in (1, p):
                transfer, goodman = weights(p, d, k, p + 1)
                endpoint_ratios.append(goodman / transfer)
            endpoint = min(endpoint_ratios)
            assert criterion == (endpoint >= 1)
            if p <= 20 and d <= 2*p - 1:
                s = 2*p - d
                for k in range(1, p + 1):
                    initial_transfer, initial_goodman = weights(p, d, k, p + 1)
                    assert initial_goodman / initial_transfer >= endpoint
                    for n in (p + 1, p + 2, 2*p + 1, 4*p):
                        transfer, goodman = weights(p, d, k, n)
                        ratio = Q(2*k*factorial(d - p + k - 1), factorial(p + k))
                        ratio *= Q(prod(n + j for j in range(p - s, p + 1)), n + k)
                        assert goodman / transfer == ratio >= initial_goodman / initial_transfer
                        entry_checks += 1
            if d <= 2*p and 2**(2*p - d) >= Q((p + 1)*(p + 2), 2*(2*p + 1)):
                assert criterion
            degree_checks += 1
    return entry_checks, degree_checks


if __name__ == "__main__":
    entries, degrees = check_threshold()
    print(f"Verified {entries} exact denominator transfer comparisons")
    print(f"Verified {degrees} exact degree threshold comparisons")
