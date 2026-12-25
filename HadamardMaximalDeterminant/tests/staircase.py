"""Exact positive-border maxima for two free pendant partitions."""
from forest import tails
from pendant_exchange import certificates, envelope
from row_compression import RECORD


def staircase(left, right, s, l, r, e):
    """Return the best positive score (zero if none) and edge comparisons."""
    if s <= 0:
        return 0, 0
    assert l > 0 and r > 0 and l*r >= s*e
    best = steps = 0
    j = len(right)-1
    for u, v in left:
        b, p = s*u-l*v, r*u-e*v
        if b <= 0:
            break
        assert p > 0
        while j:
            a, c = right[j]
            x, y = right[j-1]
            steps += 1
            if b*(a-x) > p*(c-y):
                break
            j -= 1
        a, c = right[j]
        best = max(best, b*a-p*c)
    assert steps <= len(left)+len(right)-1
    return best, steps


def coefficients(k, m, a, b):
    # Adjacent roots of sizes k,m and fixed disjoint tail pair (a,b).
    t = 4*a-b
    s = (25+5*(k+m))*t-5*(k+m)*a
    l = (5+m)*((5-k)*a+k*t)
    r = (5+k)*((5-m)*a+m*t)
    e = 5*(k+m)*a+k*m*t
    return s, l, r, e


def direct(k, m, i, j, a, b):
    """Independent shifted-core test and response as in double_star.scan."""
    best = 0
    for _, u, v in tails(i):
        h = 5*u+k*(u-v)
        if h <= 0:
            continue
        for _, x, y in tails(j):
            g = 5*x+m*(x-y)
            det = h*g-k*m*u*x
            if det <= 0:
                continue
            adj = ((5*v+k*(u-v))*g+(5*y+m*(x-y))*h
                   - k*m*(v*x+y*u+2*(u-v)*(x-y)))
            best = max(best, (4*a-b)*det-a*adj)
    return best


def audit(n):
    for i in range(1, n-2):
        certificates(i)
        chain = envelope(i)
        assert all(u*y > v*x for (u, v), (x, y) in zip(chain, chain[1:]))
    groups = pairs = steps = skipped = peak = 0
    for k in range(1, (n-2)//2+1):
        for m in range(k, n-k-1):
            spare = n-k-m
            for i in range(1, spare):
                for j in range(1, spare-i+1):
                    if k == m and i > j:
                        continue
                    for _, a, b in tails(spare-i-j):
                        value, work = staircase(envelope(i), envelope(j),
                                                *coefficients(k, m, a, b))
                        assert value == direct(k, m, i, j, a, b), (k, m, i, j, a, b)
                        score = value*5**(k+m-2)
                        peak = max(peak, score)
                        count = len(tails(i))*len(tails(j))
                        pairs += count
                        groups += 1
                        steps += work
                        if score <= (RECORD >> 22)**2:
                            skipped += count
    return groups, pairs, steps, skipped, peak


if __name__ == "__main__":
    result = audit(23)
    assert result == (54344, 1656846, 136202, 1406109, 499234185791015625)
    print(result)
