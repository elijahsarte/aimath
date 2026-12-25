"""Exact binary search across all balanced clique counts."""
from forest import tails
from quotient_runs import optimum as by_runs, point


def optimum(n, s, c):
    """Maximum unrestricted partition score and least maximizing count."""
    if n < 0:
        raise ValueError("negative partition size")
    if not n:
        return s, 0

    def score(k):
        a, b = point(n, k)
        return s*a-c*b

    if c <= 0:
        first, last = score(1), score(n)
        return (first, 1) if first >= last else (last, n)

    lo, hi = 1, n
    while lo < hi:
        mid = (lo+hi)//2
        if score(mid) < score(mid+1):
            lo = mid+1
        else:
            hi = mid
    return score(lo), lo


def audit():
    for n in range(24):
        for c in range(-3, 4):
            for s in range(-10, 21):
                best, neg = max((s*a-c*b, -len(p)) for p, a, b in tails(n))
                assert optimum(n, s, c) == (best, -neg)

    triples = boundaries = 0
    for n in range(2, 152):
        points = [point(n, k) for k in range(1, n+1)]
        edges = [(x-a, y-b) for (a, b), (x, y) in zip(points, points[1:])]
        for k, (d, u) in enumerate(edges, 1):
            assert d > 0
            if k > 1:
                e, v = edges[k-2]
                assert v*d < u*e
                triples += 1
            boundaries += n//k != n//(k+1)
            a, b = points[k-1]
            assert optimum(n, u, d) == (u*a-d*b, k)
            for offset in (-1, 1):
                assert optimum(n, u+offset, d) == by_runs(n, u+offset, d)
        a, b = points[0]
        x, y = points[-1]
        assert optimum(n, b-y, a-x) == ((b-y)*a-(a-x)*b, 1)

    for s, c in [(4, 1), (2500, 1), (0, -1), (-10000, -3)]:
        assert optimum(10000, s, c) == by_runs(10000, s, c)
    print(triples, "strict turns,", boundaries, "quotient-changing edges")


if __name__ == "__main__":
    audit()
