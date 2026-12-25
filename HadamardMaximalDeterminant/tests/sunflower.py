"""Order 23 with a common clique of size k and at least three petals."""
from itertools import product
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
    if rows and not any(min(v) > 0 or max(v) < 0 for v in gaps):
        assert (k, p, t) == (3, (1,)*3, (10,) + (1,)*7)
        assert all(sum(row[1:4])**2 + sum(row[5:])**2 >= 10 for row in rows)
        assert min(a+b for a, b in zip(gaps[2], gaps[5], strict=True)) == 48
        return len(rows), 1
    return len(rows), 0

def verify():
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
            count, extra = audit(k, p, t, score)
            live += bool(count)
            exceptional += extra
            roots += count

    assert (total, big, squares, live, roots, exceptional) == (83243, 3871, 30, 29, 123, 1)
    print(total, "configurations,", big, "above record,", squares, "squares,",
          live, "with roots,", roots, "profiles, 0 left")


if __name__ == "__main__":
    verify()
