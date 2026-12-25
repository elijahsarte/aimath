"""Order 23 with a common clique of size k and at least three petals."""
from itertools import combinations, product
from math import isqrt, lcm

from cliques import partitions
from overlap import bordered, determinant
from row_compression import RECORD
from windmill import choices, pair


def scan(k):
    for n in range(3, 24-k):
        tails = [(t, pair(t)) for t in partitions(23-k-n, 23)]
        for p in partitions(n, n):
            if len(p) < 3:
                continue
            a, b = pair(p)
            h = 5*a + k*(a-b)
            for t, (c, d) in tails:
                yield p, t, 5**(k-1)*((4*h-k*a-(5-k)*b)*c-h*d)


def residuals(k, p, t):
    L = lcm(*(5+j for j in p+t))

    def dot(parts, sums):
        return sum(L//(5+j)*x for j, x in zip(parts, sums, strict=True))

    r = L-dot(p, p)
    h = 5*L+k*r
    delta = h*(4*L-dot(p, p)-dot(t, t))-k*r*r
    assert h > 0 and delta > 0
    for x, y in product(choices(p), choices(t)):
        v = dot(p, x)
        u = v+dot(t, y)
        q = dot(p+t, [i*i for i in x+y])
        for z in range(k%2, k+1, 2):
            w = L*z-k*v
            loss = h*(q-3*L)+10*L*z*v-5*k*v*v+r*L*z*z
            yield (z, x, y), delta*loss-5*(h*u+r*w)**2


def verify_modular():
    """Check the Lean polynomial including its scale and full profile domain."""
    profiles = set()
    roots = set()
    for (z, x, tail), value in residuals(3, (1,)*4, (8, 4, 1, 1, 1, 1)):
        a, b, *isolated = tail
        u, v = sum(x), sum(isolated)
        loss = 72*a*a + 104*b*b - 1560 + 260*z*u - 65*u*u + 52*z*z
        equation = 363*loss - 5*(65*u + 78*v + 36*a + 52*b + 26*z)**2
        assert 78**2 * value == 234**4 * equation
        profile = z, u, v, a, b
        profiles.add(profile)
        if not equation:
            roots.add(profile)
    even = range(-4, 5, 2)
    assert profiles == set(product((1, 3), even, even, range(-8, 9, 2), even))
    assert len(roots) == 7
    assert {z*z + 2*b*b for z, _, _, _, b in roots} == {9, 41}


def energy_width(groups, sizes, rows, gaps):
    """Minimum number of block classes in a separating sum of squares."""
    if not rows:
        return 0
    energies = []
    for i, group in enumerate(groups):
        m = sum(sizes[j] for j in group)
        # Each ordered pair inside a clique adds 4 to the baseline Gram sum.
        target = m*(24-m) + 4*sum(sizes[j]*(sizes[j]-1) for j in group)
        values = [23*sum(row[j] for j in group)**2-target for row in rows]
        assert values == gaps[i*(i+3)//2]
        energies.append(values)
    for width in range(1, len(groups)+1):
        for subset in combinations(energies, width):
            totals = list(map(sum, zip(*subset, strict=True)))
            if min(totals) > 0 or max(totals) < 0:
                return width
    # On the remaining support, hub square + twice four-clique square
    # is 9 or 41. Its required total is not 9*23 modulo 32.
    assert sizes == (3, 1, 1, 1, 1, 8, 4, 1, 1, 1, 1)
    assert groups[3] == [6]
    assert {r[0]**2 + 2*r[6]**2 for r in rows} == {9, 41}
    assert (87 + 2*128 - 9*23) % 32 == 8
    return None


def audit(k, p, t, score):
    sizes = (k,) + p + t
    labels = [i for i, n in enumerate(sizes) for _ in range(n)]

    def entry(i, j):
        if i == j:
            return 23
        a, b = sorted((labels[i], labels[j]))
        return 3 if a == b or (a == 0 and b <= len(p)) else -1

    gram = [[entry(i, j) for j in range(23)] for i in range(23)]
    det = determinant(gram)
    assert det == score * 4**22
    checked = set()
    rows = []
    for (z, x, y), value in residuals(k, p, t):
        if (k, p, t) == (3, (1,)*3, (10,) + (1,)*7):
            b = y[0]
            v = 5*sum(x)
            u = v + 5*sum(y[1:]) + 2*b
            loss = 195*(2*b*b - 40) + 300*z*v - 15*v*v + 450*z*z
            assert value == 9075*loss - 5*(195*u + 15*(30*z - 3*v))**2
        if not value or z not in checked:
            assert bool(bordered(gram, sizes, (z,) + x + y)) == bool(value)
            checked.add(z)
        if not value:
            rows.append((z,) + x + y)
    groups = [[0]]
    for indices in (range(1, 1+len(p)), range(1+len(p), len(sizes))):
        groups.extend([i for i in indices if sizes[i] == j]
                      for j in sorted({sizes[i] for i in indices}))
    gaps = []
    for i, g in enumerate(groups):
        for f in groups[:i+1]:
            target = sum(gram[a][b] for a in range(23) if labels[a] in g
                         for b in range(23) if labels[b] in f)
            gaps.append([23*sum(row[a] for a in g)*sum(row[b] for b in f)-target
                         for row in rows])
    width = energy_width(groups, sizes, rows, gaps)
    if rows and not any(min(v) > 0 or max(v) < 0 for v in gaps):
        assert (k, p, t) == (3, (1,)*3, (10,) + (1,)*7)
        assert all(sum(row[1:4])**2 + sum(row[5:])**2 >= 10 for row in rows)
        assert min(a+b for a, b in zip(gaps[2], gaps[5], strict=True)) == 48
        assert width == 2
        return len(rows), 1, width
    return len(rows), 0, width


def verify():
    verify_modular()
    widths = {}
    total = big = squares = live = roots = exceptional = 0
    for k in range(2, 21):
        for p, t, score in scan(k):
            total += 1
            if score <= (RECORD >> 22)**2:
                continue
            big += 1
            if isqrt(score)**2 != score:
                continue
            squares += 1
            count, extra, width = audit(k, p, t, score)
            widths[width] = widths.get(width, 0) + 1
            live += bool(count)
            exceptional += extra
            roots += count

    assert (total, big, squares, live, roots, exceptional) == (83243, 3871, 30, 29, 123, 1)
    assert widths == {0: 1, 1: 26, 2: 2, None: 1}
    print("Energy exclusions: 26 single, 2 paired, 1 modular")
    print(total, "configurations,", big, "above record,", squares, "squares,",
          live, "with roots,", roots, "profiles, 0 left")


if __name__ == "__main__":
    verify()
