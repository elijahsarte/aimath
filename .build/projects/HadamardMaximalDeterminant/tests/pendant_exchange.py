"""Exact upper envelope for arbitrary clique tails and pendant partitions."""
from functools import cache

from forest import flowers, tails
from row_compression import RECORD
from windmill import pair


@cache
def envelope(n):
    """Lower convex chain of (det, response) for nonnegative response cost."""
    if not n:
        return ((1, 0),)
    chain = []
    for count in range(1, n+1):
        q, r = divmod(n, count)
        a, b = pair((q+1,)*r + (q,)*(count-r))
        assert not chain or chain[-1][0] < a
        while len(chain) >= 2:
            (x, y), (u, v) = chain[-2:]
            if (v-y)*(a-u) < (b-v)*(u-x):
                break
            chain.pop()
        chain.append((a, b))
    return tuple(chain)


def maximum(n, s, c):
    assert c >= 0
    return max(s*a-c*b for a, b in envelope(n))


def certificates(n):
    chain = envelope(n)
    for _, a, b in tails(n):
        if (a, b) in chain:
            continue
        (x, y), (u, v) = next((p, q) for p, q in zip(chain, chain[1:])
                              if p[0] <= a <= q[0])
        left, right = u-a, a-x
        assert (left+right)*a == left*x+right*u
        assert left*y+right*v <= (left+right)*b


def scan(n, threshold):
    """Yield all above-threshold descriptions, including unbalanced tails."""
    for size in range(3, n+1):
        spare = n-size
        for key, a, b in flowers(size):
            if maximum(spare, 4*a-b, a) <= threshold:
                continue
            for tail, x, y in tails(spare):
                score = (4*a-b)*x-a*y
                if score > threshold:
                    yield key, tail, score


def audit():
    threshold = (RECORD >> 22)**2
    total = skipped = 0
    expected = []
    for size in range(3, 24):
        spare = 23-size
        for key, a, b in flowers(size):
            bound = maximum(spare, 4*a-b, a)
            scores = [(4*a-b)*x-a*y for _, x, y in tails(spare)]
            assert bound == max(scores)
            total += len(scores)
            if bound <= threshold:
                skipped += len(scores)
            for (tail, _, _), score in zip(tails(spare), scores, strict=True):
                if score > threshold:
                    expected.append((key, tail, score))
    assert list(scan(23, threshold)) == expected
    return total, skipped, len(expected), max(score for _, _, score in expected)


if __name__ == "__main__":
    for n in range(24):
        certificates(n)
    counts = (sum(len(tails(n)) for n in range(24)),
              sum(len(envelope(n)) for n in range(24)))
    assert counts == (5763, 277)
    result = audit()
    assert result == (141549, 107949, 21062, 502166381835937500)
    print(counts, result)
