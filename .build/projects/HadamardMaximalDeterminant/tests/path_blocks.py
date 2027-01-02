"""Order 23: clique blow-ups of a path, with disjoint clique tails."""
from itertools import accumulate
from math import gcd, isqrt

from forest import tails, certify
from overlap import bordered, determinant
from windmill import choices
from row_compression import RECORD


def scan():
    def extend(p, n, d, prev, e, b):
        if len(p) >= 4 and p <= p[::-1]:
            factor = 5**(23-n-len(p))
            for t, c, f in tails(n):
                yield p, t, factor*((4*d-b)*c-d*f)
        for m in range(1, n+1):
            h = (5+m)*d - (p[-1] if p else 0)*m*prev
            if h <= 0:
                break
            v, rem = divmod(b*h+m*e*e, d)
            assert not rem
            yield from extend(p+(m,), n-m, h, d, h-m*e, v)
    yield from extend((), 23, 1, 0, 1, 0)


def adjugate(g):
    """Fraction-free Gauss-Jordan, checking positive leading minors."""
    n = len(g)
    rows = [r + [int(i == j) for j in range(n)] for i, r in enumerate(g)]
    prev = 1
    for i, r in enumerate(rows):
        pivot = r[i]
        assert pivot > 0
        for j, v in enumerate(rows):
            if j != i:
                rows[j] = [(pivot*a-v[i]*b)//prev for a, b in zip(v, r)]
        prev = pivot
    return [r[n:] for r in rows]


def profiles(g, sizes, k, det):
    # 20 adj(G) - det(G) I is constant on every block rectangle.
    adj = adjugate(g)
    labels = [i for i, m in enumerate(sizes) for _ in range(m)]
    starts = list(accumulate((0,)+sizes[:-1]))
    q = [[20*adj[i][j]-det*(i == j) for j in starts] for i in starts]
    assert all(20*adj[i][j]-det*(i == j) == q[a][b]
               for i, a in enumerate(labels) for j, b in enumerate(labels))
    scale = gcd(det, *(x for r in q for x in r))
    q = [[x//scale for x in r] for r in q]
    det //= scale
    # Process interchangeable tail cliques first.
    def visit(z, value):
        i = len(z)
        if i == len(sizes):
            if value == 0:
                assert bordered(g, sizes, z) == 0
                yield z
            return
        linear = 2*sum(a*b for a, b in zip(q[i], z))
        m = sizes[i]
        for x in range(-m if i != k else m%2, m+1, 2):
            yield from visit(z+(x,), value+x*(linear+x*q[i][i]))

    for t in choices(sizes[:k]):
        value = 3*det+sum(x*sum(a*b for a, b in zip(r, t))
                          for x, r in zip(t, q))
        yield from visit(t, value)


def audit(p, t, score, *, capture=None):
    sizes = t+p
    labels = [i for i, m in enumerate(sizes) for _ in range(m)]
    g = [[23 if i == j else 3 if a == b or
          (min(a, b) >= len(t) and abs(a-b) == 1) else -1
          for j, b in enumerate(labels)] for i, a in enumerate(labels)]
    return audit_blocks(g, sizes, t, score, capture=capture)


def audit_blocks(g, sizes, t, score, *, capture=None):
    labels = [i for i, m in enumerate(sizes) for _ in range(m)]
    det = determinant(g)
    assert det == score << 44
    rows = list(profiles(g, sizes, len(t), det))
    if not rows:
        return 0
    groups = [[i] for i in range(len(t), len(sizes))]
    groups += [[i for i, x in enumerate(t) if x == m] for m in sorted(set(t))]
    sums = [[sum(z[i] for i in u) for z in rows] for u in groups]
    blocks = [[i for i, x in enumerate(labels) if x in u] for u in groups]
    equations = [[1]*len(rows)+[23]]
    for i, u in enumerate(blocks):
        for j, v in enumerate(blocks[:i+1]):
            target = sum(g[a][b] for a in u for b in v)
            vals = [x*y for x, y in zip(sums[i], sums[j])]
            if 23*min(vals) > target or 23*max(vals) < target:
                return 1
            equations.append(vals+[target])
    certify(equations)
    if capture is not None:
        capture(equations)
    return 2


def verify():
    counts = {}
    for p, t, s in scan():
        row = counts.setdefault(len(p), [0]*5)
        row[0] += 1
        if s > (RECORD >> 22)**2:
            row[1] += 1
            if isqrt(s)**2 == s:
                row[2+audit(p, t, s)] += 1
    totals = tuple(map(sum, zip(*counts.values())))
    print("Blocks, shifted positive, above record, no roots, interval, modular")
    for k, row in counts.items():
        print(k, *row)
    print("Total", *totals)
    assert totals == (7253021, 2033648, 33, 112, 22)


if __name__ == "__main__":
    verify()
