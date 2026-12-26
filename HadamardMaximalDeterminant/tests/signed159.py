"""Eliminate the single negative edge at T=159 by direct determinants."""
from itertools import combinations
from components151 import components, RECORD
from order159 import exceptional


def graphs():
    parts = [(g, e, p) for g, e, p in components([1000]*5, 18, adjacency=True) if e]

    def visit(first, rows, edges, paths):
        if edges == 18:
            yield rows+(0,)*(23-len(rows)), paths
            return
        for i in range(first, len(parts)):
            g, e, p = parts[i]
            if edges+e <= 18 and paths+p <= 4 and len(rows)+len(g) <= 23:
                yield from visit(i, rows+tuple(r << len(rows) for r in g), edges+e, paths+p)

    yield from visit(0, (), 0, 0)


def determinant(rows, x, y):
    a = [[23 if i == j else 4*((r >> j) & 1)-1 for j in range(23)]
         for i, r in enumerate(rows)]
    a[x][y] = a[y][x] = -5
    prev = 1
    for k in range(22):
        pivot = a[k][k]
        if pivot <= 0:
            return 0
        for i in range(k+1, 23):
            for j in range(i, 23):
                num = pivot*a[i][j]-a[k][i]*a[k][j]
                assert num % prev == 0
                a[i][j] = num//prev
        prev = pivot
    return a[-1][-1]


def scan():
    allowed = set(exceptional())
    assert all(e == -1 and (v+2*u-34)//2-3*c <= 4 for e, v, c, u in allowed)
    best = count = 0
    for g, paths in graphs():
        deg = [r.bit_count() for r in g]
        squares = sum(d*d for d in deg)
        triangles, rem = divmod((squares-36)//2-paths, 3)
        assert rem == 0
        for x, y in combinations(range(23), 2):
            if g[x] >> y & 1:
                continue
            u = deg[x]+deg[y]-2
            v = squares-2*u-2
            c = triangles-(g[x] & g[y]).bit_count()
            if (-1, v, c, u) in allowed:
                count += 1
                best = max(best, determinant(g, x, y))
    print(count, best, RECORD**2)
    assert best <= RECORD**2


if __name__ == "__main__":
    scan()
