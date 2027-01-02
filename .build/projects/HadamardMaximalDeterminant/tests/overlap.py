"""Order 23: one overlapping pair of cliques plus disjoint cliques."""

from itertools import combinations_with_replacement, groupby, product
from cliques import partitions, score, moments
from row_compression import RECORD
from math import isqrt, lcm


def candidates():
    for a in range(1, 12):
        for b in range(a, 23 - a):
            for c in range(1, 24 - a - b):
                d = (5 + a) * (5 + b)
                r = 25 - a * b
                h = 5 * d + c * r
                if h <= 0:
                    continue
                for tail in partitions(23 - a - b - c, 23):
                    p = (a, b) + tail
                    A = 1
                    for j in p:
                        A *= (5 + j) * 5 ** (j - 1)
                    N, rem = divmod(
                        5 ** (c - 1) * (score(p) * h * d - A * c * r * r), d * d
                    )
                    assert rem == 0
                    if N > (RECORD >> 22) ** 2 and isqrt(N) ** 2 == N:
                        yield (a, b, c, tail), N


def profiles(a, b, c, tail):
    p = (a, b) + tail
    L = lcm(*[5 + j for j in p])
    weights = [L // (5 + j) for j in p]
    r = 25 - a * b
    d = (5 + a) * (5 + b)
    h = 5 * d + c * r
    delta = h * (4 * L - sum(j * w for j, w in zip(p, weights))) - c * r * (
        L - a * weights[0] - b * weights[1]
    )
    groups = [(j, len(list(g))) for j, g in groupby(tail)]
    choices = [combinations_with_replacement(range(-j, j + 1, 2), n) for j, n in groups]
    for blocks in product(*choices):
        t = sum(blocks, ())
        for x, y, z in product(*(range(-j, j + 1, 2) for j in (a, b, c))):
            if (x + y + z + sum(t)) % 4 != 3:
                continue
            v = x * weights[0] + y * weights[1]
            u = v + sum(w * i for w, i in zip(weights[2:], t))
            q = sum(w * i * i for w, i in zip(weights, (x, y) + t))
            W = L * z - c * v
            loss = h * ((q - 3 * L) * L + 2 * z * v * L - c * v * v) + r * W * W
            if loss * delta == 5 * L * (h * u + r * W) ** 2:
                yield (x, y, z) + t


def stats(a, b, c, tail, profile=None):
    groups = [[i] for i in range(3)]
    groups += [[3 + i for i, j in enumerate(tail) if j == s] for s in sorted(set(tail))]
    sizes = (a, b, c) + tail
    yield from moments(tail, None if profile is None else profile[3:])
    for i, g in enumerate(groups):
        for j, f in enumerate(groups[: i + 1]):
            if profile is None:
                m, n = sum(sizes[k] for k in g), sum(sizes[k] for k in f)
                if i == j:
                    yield 20 * m + 4 * m * sizes[g[0]] - m * m
                else:
                    yield m * n * (3 if i == 2 else -1)
            else:
                yield sum(profile[k] for k in g) * sum(profile[k] for k in f)


def determinant(matrix):
    """Bareiss elimination. All proper leading minors must be nonzero."""
    prev = 1
    while len(matrix) > 1:
        pivot = matrix[0][0]
        assert pivot
        matrix = [
            [(pivot * x - row[0] * y) // prev for x, y in zip(row[1:], matrix[0][1:])]
            for row in matrix[1:]
        ]
        prev = pivot
    return matrix[0][0]


def gram(p):
    a, b, c, tail = p
    sizes = (a, b, c) + tail
    labels = [i for i, j in enumerate(sizes) for _ in range(j)]
    return [
        [
            23 if i == j else 3 if u == v or {u, v} in ({0, 2}, {1, 2}) else -1
            for j, v in enumerate(labels)
        ]
        for i, u in enumerate(labels)
    ]


def bordered(G, sizes, z):
    y = [1 if 2 * k < n + x else -1 for n, x in zip(sizes, z) for k in range(n)]
    return determinant([row + [x] for row, x in zip(G, y)] + [y + [1]])


def check_matrix(p, N, zs):
    """Independent full-size determinant and bordered determinant checks."""
    G = gram(p)
    sizes = p[:3] + p[3]
    assert determinant(G) == N << 44
    for z in zs:
        assert bordered(G, sizes, z) == 0


def check_separation(expected):
    """Audit the Lean polynomial even on rejected, unsorted columns."""
    sizes = (1, 5, 4, 5, 5, 2, 1)
    G = gram((1, 5, 4, sizes[3:]))
    scale = None
    accepted = set()
    negative = []
    for row in product(*(range(-j, j + 1, 2) for j in sizes[:-1])):
        x, y, z, a, b, t = row
        v = 35*x + 21*y
        u = v + 21*(a+b) + 30*t + 35
        q = 70 + 21*(y*y + a*a + b*b) + 30*t*t
        w = 210*z - 4*v
        f = 144500 * (380 * ((q-630)*210 + 420*z*v - 4*v*v) + 20*w*w)
        f -= 1050 * (380*u + 20*w)**2
        col = row + (1,)
        det = bordered(G, sizes, col)
        if scale is None:
            assert f and det
            scale = (f, det)
        assert f * scale[1] == det * scale[0]
        if (a+b)*(t+2) < 0:
            negative.append(f)
        if not f:
            if sum(col) % 4 != 3:
                col = tuple(-i for i in col)
            accepted.add(col[:3] + tuple(sorted(col[3:5])) + col[5:])
    assert accepted == set(expected)
    assert len(negative) == 1800 and all(negative)
    print("6480 bordered determinants checked, all 1800 negative products excluded")


def verify():
    squares = list(candidates())
    assert len(squares) == 35
    remaining = {}
    for p, N in squares:
        zs = list(profiles(*p))
        check_matrix(p, N, zs)
        if not zs:
            continue
        columns = zip(*(stats(*p, z) for z in zs))
        if all(
            23 * min(v) <= b <= 23 * max(v)
            for v, b in zip(columns, stats(*p), strict=True)
        ):
            remaining[p] = zs

    path = remaining.pop((1, 1, 1, (5,) * 4))
    assert len(path) == 9
    assert all(sum(t * t for t in z[3:]) >= 46 * (1 + z[0] * z[1]) for z in path)
    assert 4 * 5 * (20 + 3 * 5) < 46 * (23 - 1)

    other = remaining.pop((1, 5, 4, (5, 5, 2, 1)))
    assert len(other) == 13
    check_separation(other)
    assert all((u + v) * (t + 2 * w) >= 0 for _, _, _, u, v, t, w in other)
    assert -10 * (2 + 2 * 1) < 0
    assert not remaining
    print("35 square candidates, 2 after moments, 0 after combined inequalities")


if __name__ == "__main__":
    verify()
