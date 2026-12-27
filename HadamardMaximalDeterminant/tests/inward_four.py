"""Four inward moves suffice at the order-23 record threshold."""
from fractions import Fraction as Q
from math import factorial, prod
from row_compression import RECORD


def partitions(n, floor=1):
    if not n:
        yield ()
    for j in range(floor, n+1):
        for suffix in partitions(n-j, j):
            yield (j,)+suffix


def block(parts):
    a, b = 1, 0
    for j in parts:
        a, b = a*(20+4*j), b*(20+4*j)+j*a
    return (a-b)*20**(sum(parts)-len(parts))


def verify():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    assert RECORD**2 > 399*v
    assert 70*413**20*23**2 < RECORD**2*20**20
    threshold = Q(97, 100)*v
    assert 61*422**20 < threshold*20**20
    assert 62*421**20 < threshold*20**20
    assert Q(2*29, 62) > Q(7, 9)
    for i in range(54, 62):
        mean = Q(483-i, 20)
        var = 21*23**2+1682-(i+1)**2-Q((483-i-1)**2, 20)
        assert var > 0
        # Log loss for the other twenty eigenvalues.
        loss = var/(2*mean*mean+Q(4, 3)*mean*(i+1-mean))
        assert i*mean**20 < threshold*sum(loss**j/factorial(j) for j in range(6))
    def step(p, delta, ceiling):
        return p+4*(p-((20-delta)**2-4)*ceiling)/(18-delta)
    for p in (RECORD**2, u):
        assert step(p, Q(3, 5), threshold) >= step(p, Q(7, 9), v)
    p = RECORD**2
    for _ in range(5):
        p = step(p, Q(7, 9), v)
    assert p > u
    print(v, u, p//v, "fifth move exceeds the relaxation")


if __name__ == "__main__":
    verify()

def exceptional_profiles():
    from itertools import combinations_with_replacement

    v, u = (max(map(block, partitions(n))) for n in (21, 23))

    def step(p, d):
        return p+4*(p-((20-d)**2-4)*v)/(18-d)

    survivors = []
    for count in range(1, 5):
        for entries in combinations_with_replacement((-9, -5, 7, 11), count):
            # Move the most restrictive entries first.
            costs = {11: (6, 2), -9: (Q(23, 5), Q(7, 9)), -5: (Q(7, 9),), 7: (2,)}
            p = Q(RECORD**2)
            for d in sorted((d for z in entries for d in costs[z]), reverse=True):
                p = step(p, d)
            if p <= u:
                survivors.append(entries)
    assert survivors == [(-5,), (7,), (-5, -5), (-5, 7), (7, 7),
                         (-5, -5, -5), (-5, -5, 7), (-5, -5, -5, -5)]
    print(survivors)


if __name__ == "__main__":
    exceptional_profiles()

def four_row_constraint():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    for lam, cap in [(62, v), (70, Q(97, 100)*v)]:
        p = 399*v
        for d in [Q(106, lam)] + [Q(7, 9)]*3:
            p += 4*(p-((20-d)**2-4)*cap)/(18-d)
            cap = v
        assert p > u


if __name__ == "__main__":
    four_row_constraint()


def disjoint_pairs():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    for norms in [(45, 37), (37, 37, 37), (45, 29, 29, 29)]:
        check_norms(v, u, norms)
    for norms in [(45, 29, 29), (37, 37, 29, 29)]:
        check_norms(v, u, norms, 61)


def check_norms(v, u, norms, large=62):
    from itertools import product
    for caps in product((large, 70), repeat=len(norms)):
        p = 399*v
        for norm, lam in zip(norms, caps):
            d = Q(2*norm, lam)
            cap = v if lam == large else Q(97, 100)*v
            p += 4*(p-((20-d)**2-4)*cap)/(18-d)
        for _ in range(4-len(norms)):
            d = Q(7, 9)
            p += 4*(p-((20-d)**2-4)*v)/(18-d)
        assert p > u


if __name__ == "__main__":
    disjoint_pairs()


def record_threshold():
    from itertools import product
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    lam = Q(304, 5)
    cap = Q(971, 1000)*v
    assert lam*((483-lam)/20)**20 < cap
    for cases in product(((lam, v), (70, cap)), repeat=3):
        p = RECORD**2
        for n, (limit, ceiling) in zip((37, 37, 29), cases):
            d = 2*Q(n)/limit
            p += 4*(p-((20-d)**2-4)*ceiling)/(18-d)
        d = Q(7, 9)
        p += 4*(p-((20-d)**2-4)*v)/(18-d)
        assert p > u


if __name__ == "__main__":
    record_threshold()


def sign_bound():
    from itertools import product
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    threshold = Q(97, 100)*v
    assert 61*422**20 < threshold*20**20
    for i in range(500, 610):
        lo, hi = Q(i, 10), Q(i+1, 10)
        b = (483-lo)/20
        var = 21*23**2+1514-hi**2-(483-hi)**2/20
        loss = max(0, var)/(2*b*b+Q(4, 3)*b*(hi-b))
        assert lo*b**20 < threshold*sum(loss**j/factorial(j) for j in range(6))

    def step(p, d, cap):
        return p+4*(p-((20-d)**2-4)*cap)/(18-d)

    for p in (RECORD**2, u):
        assert step(p, Q(3, 5), threshold) >= step(p, Q(21, 25), v)
    for cases in product(((Q(304, 5), v), (70, Q(971, 1000)*v)), repeat=2):
        p = RECORD**2
        for n, (limit, cap) in zip((45, 29), cases):
            p = step(p, 2*Q(n)/limit, cap)
        for _ in range(2):
            p = step(p, Q(21, 25), v)
        assert p > u


if __name__ == "__main__":
    sign_bound()


def two_large():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    for lam, cap in [(60, 995), (61, 970), (62, 950)]:
        assert 1000*lam*(483-lam)**20 < cap*v*20**20
    for i in range(4900, 6100):
        lo, hi = Q(i, 100), Q(i+1, 100)
        b = (483-lo)/20
        var = 21*23**2+1472-hi**2-(483-hi)**2/20
        loss = max(0, var)/(2*b*b+Q(4, 3)*b*(hi-b))
        assert 1000*lo*b**20 < 985*v*sum(loss**j/factorial(j) for j in range(6))

    def step(p, d, cap=1000):
        return p+4*(p-((20-d)**2-4)*v*Q(cap, 1000))/(18-d)

    for p in (RECORD**2, u):
        for d, cap in [(Q(74, 61), 995), (Q(74, 70), 970)]:
            assert step(p, d, cap) >= step(p, Q(37, 30))
        for d, cap in [(Q(21, 25), 985), (Q(42, 62), 970), (Q(3, 5), 950)]:
            assert step(p, d, cap) >= step(p, Q(6, 7))
    p = RECORD**2
    for d in [Q(37, 30)]*2+[Q(6, 7)]*2:
        p = step(p, d)
    assert p > u


if __name__ == "__main__":
    two_large()


def exclude_heavy():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    for i in range(4820, 6000):
        lo, hi = Q(i, 100), Q(i+1, 100)
        b = (483-lo)/20
        var = 21*23**2+42*(Q(241, 5)-23)+380-hi**2-(483-hi)**2/20
        loss = max(0, var)/(2*b*b+Q(4, 3)*b*(hi-b))
        assert 1000*lo*b**20 < 995*v*sum(loss**j/factorial(j) for j in range(6))

    def step(p, d, cap=1000):
        return p+4*(p-((20-d)**2-4)*v*Q(cap, 1000))/(18-d)

    for p in (RECORD**2, u):
        for d, cap in [(Q(90, 61), 995), (Q(90, 70), 970)]:
            assert step(p, d, cap) >= step(p, Q(3, 2))
        for d, cap in [(Q(6, 7), 995), (Q(21, 25), 985),
                       (Q(42, 62), 970), (Q(3, 5), 950)]:
            assert step(p, d, cap) >= step(p, Q(210, 241))
    p = step(RECORD**2, Q(3, 2))
    for _ in range(3):
        p = step(p, Q(210, 241))
    assert p > u


if __name__ == "__main__":
    exclude_heavy()


def weighted_trace():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))

    def gain(p, delta, cap):
        return (p-((20-delta)**2-4)*cap*v)/(18-delta)

    for k, a, b, c, top, middle in [
            (1, 64, 47, 117, Q(115, 2), 59),
            (2, 61, 46, 93, Q(227, 4), Q(581, 10))]:
        n = 21+8*k
        x, y, z = Q(a, 1000), Q(b, 1000), Q(c, 100000)
        det = x**k*y**(21-k)*(1-z*(9*k/x+(21-k)/y))
        assert det > 0
        for cap, limit in [(Q(995, 1000), top), (Q(95, 100), middle)]:
            trace = 23*(k*x+(21-k)*y)-z*n*limit
            assert 0 < trace and trace**21 < 21**21*det*cap*v
        for p in (RECORD**2, u):
            for cap, limit in [(Q(995, 1000), middle), (Q(95, 100), 70)]:
                assert gain(p, Q(2*n)/limit, cap) >= gain(p, 2*n/top, 1)
    p = RECORD**2
    for d in [Q(296, 227), Q(116, 115), Q(116, 115), Q(210, 241)]:
        p += 4*gain(p, d, 1)
    assert p > u


if __name__ == "__main__":
    weighted_trace()


def move_graphs():
    from itertools import combinations, combinations_with_replacement, permutations
    v, u = (max(map(block, partitions(n))) for n in (21, 23))
    edges = list(combinations(range(4), 2))
    deltas = (Q(210, 241), Q(10568, 10000), Q(13507, 10000))
    survivors = {}
    for ns in combinations_with_replacement(range(3), 4):
        for mask in range(64):
            links = [e for i, e in enumerate(edges) if mask >> i & 1]
            if any(sum(i in e for e in links) > ns[i] for i in range(4)):
                continue
            for order in permutations(range(4)):
                p = Q(RECORD**2)
                remaining = list(ns)
                for i in order:
                    d = deltas[remaining[i]]
                    p += 4*(p-((20-d)**2-4)*v)/(18-d)
                    for a, b in links:
                        if i == a:
                            remaining[b] -= 1
                        if i == b:
                            remaining[a] -= 1
                if p > u:
                    break
            else:
                # Above the stability floor every large coordinate must be linked.
                if 2 in ns or ns == (1, 1, 1, 1) and not links:
                    if sum(ns) != 2*len(links):
                        continue
                survivors[ns] = survivors.get(ns, 0)+1
                if 2 in ns:
                    assert ns.count(2) == 1
                    assert sum(ns)-len(links) == 2
                    assert all(3 in e for e in links)
    assert [ns for ns in survivors if 2 in ns] == [(0, 1, 1, 2)]
    assert survivors[(1, 1, 1, 1)] == 9
    print(survivors)


if __name__ == "__main__":
    move_graphs()


def tilted_trace():
    v, u = (max(map(block, partitions(n))) for n in (21, 23))

    def step(p, delta, cap):
        return p+4*(p-((20-delta)**2-4)*cap*v)/(18-delta)

    for k, a, b, c, t, levels in [
            (1, 670, 344, 638, Q(584, 100), (10568, 10560, 10540, 10330, 10000)),
            (2, 572, 359, 519, Q(478, 100), (13507, 13498, 13470, 13200, 12800))]:
        x, y, z = Q(a, 10000), Q(b, 10000), Q(c, 10**6)
        det = x**k*y**(21-k)*(1-z*(t*t*k/x+(21-k)/y))
        assert det > 0
        top = Q(levels[0], 10000)
        hi = Q(1)
        for lower, level in zip((9998, 9990, 9950, 9500, 9000), levels):
            lo, delta = Q(lower, 10000), Q(level, 10000)
            trace = 23*(k*x+(21-k)*y)-2*z*(3*t*k+21-k)**2/delta
            assert 0 < trace and trace**21 < 21**21*det*lo*v
            for p in (RECORD**2, u):
                assert step(p, delta, hi) >= step(p, top, 1)
            hi = lo
        for p in (RECORD**2, u):
            assert step(p, Q(21+8*k, 35), hi) >= step(p, top, 1)
    p = RECORD**2
    for d in [Q(13507, 10000), Q(10568, 10000), Q(210, 241), Q(210, 241)]:
        p = step(p, d, 1)
    assert p > u


if __name__ == "__main__":
    tilted_trace()


def clone_stability():
    v = max(map(block, partitions(21)))
    ranked = sorted(((block(x), x) for x in partitions(23)), reverse=True)
    u, shape = ranked[0]
    assert shape == (3, 4, 4, 4, 4, 4)
    assert ranked[1][0] < 459*v and u < Q(45961, 100)*v

    def average(p, m):
        b = Q(8*m, 20+3*m)
        return p+b*(p/(20-b)-20*v)

    p = Q(RECORD**2)
    d = Q(10568, 10000)
    for _ in range(4):
        p += 4*(p-((20-d)**2-4)*v)/(18-d)
    assert p > Q(45842, 100)*v
    assert average(459*v, 1) > u
    p = Q(45842, 100)*v
    assert average(p, 2) > u
    assert 2*average(p, 1)-u > 459*v
    assert all(min(x) >= 3 for value, x in ranked if value > p)

    low = Q(45691, 100)*v
    assert average(low, 3) > u
    assert 2*average(low, 2)-u > p

    def defect(j, rest):
        w = Q(1, 8)+Q(j-2, 20)
        base = 20**(sum(rest)-len(rest))*prod(20+4*i for i in rest)
        return 384*20**(j-2)*((1+4*w)*block(rest)-w*base)

    best = max((defect(j, r), j, r) for j in range(3, 24)
               for r in partitions(23-j))
    assert best[0] < low and best[1:] == (3, (4,)*5)
    q = Q(RECORD**2)
    for d in [Q(13507, 10000)] + [Q(210, 241)]*3:
        q += 4*(q-((20-d)**2-4)*v)/(18-d)
    assert q > low


if __name__ == "__main__":
    clone_stability()
