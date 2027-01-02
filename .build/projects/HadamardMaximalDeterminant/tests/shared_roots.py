"""Clique roots with private, shared and isolated clique families."""
from math import isqrt

from forest import tails
from path_blocks import audit_blocks
from pendant_exchange import certificates, envelope
from row_compression import RECORD
from staircase import staircase
from windmill import pair


def matrix(k, m, left, right, shared, tail, gap):
    sizes = tail + (k, m) + left + right + shared
    i = len(tail)
    j = i+2+len(left)
    edges = set() if gap else {(i, i+1)}
    edges.update((i, h) for h in range(i+2, j))
    edges.update((i+1, h) for h in range(j, len(sizes)))
    edges.update((i, h) for h in range(j+len(right), len(sizes)))
    labels = [h for h, size in enumerate(sizes) for _ in range(size)]
    g = [[23 if r == s else 3 if a == b or (min(a, b), max(a, b)) in edges
          else -1 for s, b in enumerate(labels)] for r, a in enumerate(labels)]
    return g, sizes


def groups(n, gap, modules=tails):
    for k in range(1, (n-3)//2+1):
        for m in range(k, n-k-2):
            spare = n-k-m
            for h in range(1, spare-1):
                for shared, c, d in modules(h):
                    w = c-d
                    minor = 25*c+5*(k+m)*w+k*m*gap*(2*w-gap*c)
                    if minor <= 0:
                        continue
                    for t in range(spare-h-1):
                        for tail, a, b in tails(t):
                            f = 3*a-b
                            s = minor*f+(25-k*m*gap**2)*w*a
                            if s <= 0:
                                continue
                            loss = k*m*gap**2*c*a
                            l = (5*c+m*w)*(5*a+k*f)-loss
                            r = (5*c+k*w)*(5*a+m*f)-loss
                            e = 5*(k+m)*c*a+k*m*(c*f+(w-2*gap*c)*a)
                            assert l*r-s*e == (25*c*a-k*m*(w-gap*c)*(f-gap*a))**2
                            total = spare-h-t
                            for i in range(1, (total//2 if k == m else total-1)+1):
                                yield k, m, shared, tail, i, total-i, (s, l, r, e)


def direct(k, m, shared, tail, i, j, gap, module_pair=pair):
    # Leading minors of the full bordered Schur complement, cleared by
    # positive denominators. Avoid the bilinear coefficients and envelope.
    c, d = module_pair(shared)
    a, b = pair(tail)
    w = c-d
    off = w-gap*c
    best = 0
    for _, u, v in tails(i):
        z = w*u-c*v
        h = 5*c*u+k*z
        if h <= 0:
            continue
        for _, x, y in tails(j):
            r = w*x-c*y
            g = 5*c*x+m*r
            minor = h*g-k*m*off*off*u*x
            if minor <= 0:
                continue
            t = (3*a-b)*c*u*x+a*(z*x-c*y*u)
            det = minor*t-a*(m*h*r*r*u+k*g*z*z*x-2*k*m*off*z*r*u*x)
            if det > 0:
                value, rem = divmod(det, c*c*u*x)
                assert not rem
                best = max(best, value)
    return best


def audit(gap=0, *, modules=tails, module_pair=pair, build=matrix):
    """gap is the missing root edge indicator."""
    assert gap in (0, 1)
    for i in range(1, 20):
        certificates(i)
        chain = envelope(i)
        assert all(u*y > v*x for (u, v), (x, y) in zip(chain, chain[1:]))
    limit = (RECORD >> 22)**2
    count = skipped = pairs = above = peak = 0
    exclusions = [0]*3
    for k, m, shared, tail, i, j, coeff in groups(23, gap, modules):
        count += 1
        factor = 5**(k+m-2)
        best, _ = staircase(envelope(i), envelope(j), *coeff)
        assert best == direct(k, m, shared, tail, i, j, gap, module_pair)
        peak = max(peak, factor*best)
        pairs += len(tails(i))*len(tails(j))
        if factor*best <= limit:
            skipped += len(tails(i))*len(tails(j))
            continue
        s, l, r, e = coeff
        actual = 0
        for left, u, v in tails(i):
            base, price = s*u-l*v, r*u-e*v
            if base <= 0:
                continue
            for right, x, y in tails(j):
                value = base*x-price*y
                actual = max(actual, value)
                score = factor*value
                if score > limit:
                    above += 1
                    if isqrt(score)**2 == score:
                        g, sizes = build(k, m, left, right, shared, tail, gap)
                        exclusions[audit_blocks(g, sizes, tail, score)] += 1
        assert actual == best
    return count, pairs, skipped, above, exclusions, peak


def flower_audit(gap):
    """Allow one sunflower among the shared cliques."""
    from functools import cache
    from forest import flowers

    @cache
    def modules(n):
        result = []
        for h in range(3, n+1):
            for (hub, petals), a, b in flowers(h):
                for rest, c, d in tails(n-h):
                    result.append(((hub, petals, rest), a*c, b*c+a*d))
        return result

    @cache
    def joined_pair(shared):
        # Insert all hub-petal edges into the disconnected clique family.
        hub, petals, rest = shared
        c, d = pair((hub,)+petals+rest)
        loss = hub * 5**(hub-1) * pair(petals)[1]
        a, b = pair(rest)
        return c-loss*a, d-loss*(2*a+b)

    def build(k, m, left, right, shared, tail, gap):
        hub, petals, rest = shared
        g, sizes = matrix(k, m, left, right, (hub,)+petals+rest, tail, gap)
        start = len(g)-hub-sum(petals)-sum(rest)
        for i in range(start, start+hub):
            for j in range(start+hub, start+hub+sum(petals)):
                g[i][j] = g[j][i] = 3
        return g, sizes

    for n in range(3, 20):
        for shared, c, d in modules(n):
            assert joined_pair(shared) == (c, d)
    return audit(gap, modules=modules, module_pair=joined_pair, build=build)


if __name__ == "__main__":
    result = audit()
    assert result == (644744, 8757946, 8525431, 79331, [10, 38, 3], 494666367187500000)
    print(result)
    separated = audit(1)
    assert separated == (605375, 8614630, 8213440, 148004, [17, 86, 19], 496967926025390625)
    print(separated)
    joined = flower_audit(0)
    assert joined == (3952565, 26741182, 26709678, 13005, [1, 2, 0], 484529422851562500)
    print(joined)
    split = flower_audit(1)
    assert split == (3415170, 25210945, 25180162, 11768, [0, 5, 0], 483414565429687500)
    print(split)
