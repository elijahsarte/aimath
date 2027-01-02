"""Exact optimization of unrestricted clique partitions by quotient runs."""

from forest import tails
from windmill import pair


def runs(n):
    lo = 1
    while lo <= n:
        q = n // lo
        hi = n // q
        yield lo, hi, q
        lo = hi + 1


def point(n, k):
    """Balanced determinant and response numerator without expanding k parts."""
    q, r = divmod(n, k)
    a = 5**(n-k) * (q+5)**(k-r) * (q+6)**r
    b, rem = divmod(a * (q*(q+1)*k + 5*n), (q+5)*(q+6))
    assert rem == 0
    return a, b


def line(n, q, s, c):
    u, v = (q+5)**(q+1), 5*(q+6)**q
    d, delta = (q+5)*(q+6), q*(q+1)
    return (u-v)*(d*s-5*n*c)-u*c*delta, (u-v)*c*delta


def candidates(n, s, c):
    for lo, hi, q in runs(n):
        if lo == hi:
            yield lo
        elif c <= 0:
            yield lo
            yield hi
        else:
            intercept, step = line(n, q, s, c)
            yield min(hi, max(lo, -(-intercept // step)))


def optimum(n, s, c):
    """Return maximum score and least maximizing count for signed coefficients."""
    if n < 0:
        raise ValueError("negative partition size")
    if not n:
        return s, 0
    def score(k):
        a, b = point(n, k)
        return s*a-c*b, -k

    best, neg_count = max(map(score, candidates(n, s, c)))
    return best, -neg_count


def audit():
    for n in range(24):
        for c in range(-3, 4):
            for s in range(-10, 21):
                score, neg_k = max((s*a-c*b, -len(parts)) for parts, a, b in tails(n))
                assert optimum(n, s, c) == (score, -neg_k)

    edges = 0
    for n in range(1, 152):
        for lo, hi, q in runs(n):
            points = []
            for k in range(lo, hi+1):
                r = n % k
                ab = point(n, k)
                assert ab == pair((q+1,)*r + (q,)*(k-r))
                points.append(ab)
            for k, ((a, b), (x, y)) in enumerate(zip(points, points[1:]), lo):
                assert x > a
                for offset in (-1, 0, 1):
                    intercept, step = line(n, q, y-b+offset, x-a)
                    assert step > 0
                    scale = 5*(q+6)**q*(q+5)*(q+6)
                    assert a*(intercept-step*k) == scale*offset*(x-a)
                    crossing = -(-intercept // step)
                    assert (crossing > k) == (offset > 0)
                    if not offset:
                        assert crossing == k
                edges += 1
    n = 10000
    counts = list(candidates(n, 4, 1))
    result = optimum(n, 4, 1)
    # For k >= 5 each balanced part is <= 2000, so B/A >= n/2005 > 4.
    assert n > 4*(5+n//5)
    scores = [4*a-b for a, b in map(lambda k: point(n, k), range(1, 5))]
    assert result == (max(scores), 4) and scores[3] > max(0, *scores[:3])
    print(edges, "internal edges,", len(counts), "candidates at", n)


if __name__ == "__main__":
    audit()
