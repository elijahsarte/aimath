"""Exact positive-score certificates for bull and house substitutions."""
from itertools import combinations, permutations, product

from cographs import certify
from cycle_modules import fixed, vertices
from forest import tails
from forest_envelope import lower
from overlap import determinant


def check_templates():
    """Classify primitive quotients by labeled orbit coverage through five."""
    for n in range(3, 6):
        pairs = list(combinations(range(n), 2))
        path = {(i, i+1) for i in range(n-1)}
        templates = [] if n == 3 else [path]
        if n == 5:
            templates.extend([set(pairs)-path, path | {(0, 4)}, path | {(1, 3)}])
        covered = set()
        for edges in templates:
            orbit = {frozenset(tuple(sorted((p[i], p[j]))) for i, j in edges)
                     for p in permutations(range(n))}
            assert covered.isdisjoint(orbit)
            covered.update(orbit)
        primitive = set()
        for mask in range(1 << len(pairs)):
            edges = frozenset(e for i, e in enumerate(pairs) if mask >> i & 1)
            neighbors = [{v for v in range(n) if tuple(sorted((u, v))) in edges}
                         for u in range(n)]
            if not any(all(len(neighbors[u].intersection(group)) in (0, size)
                           for u in range(n) if u not in group)
                       for size in range(2, n)
                       for group in combinations(range(n), size)):
                primitive.add(edges)
        assert primitive == covered
        print(n, "vertices,", len(primitive), "labeled primitive graphs")


def roof(a, b, c, d, e, x, y, z, u, v, link):
    # Outer pair, inner pair, roof. The optional outer edge closes the square.
    p = a*b-link*x*y
    q = c*p-z*x*b
    r = d*p-u*y*a
    s = c*d*p-d*z*x*b-c*u*y*a-z*u*(a*b-(1-link)*x*y)
    return p, q, s, e*s-v*(z*r+u*q-2*z*u*a*b)


def direct(parts, link):
    edges = {(0, 2), (1, 3), (2, 3), (2, 4), (3, 4)}
    if link:
        edges.add((0, 1))
    labels = [(i, j) for i, part in enumerate(parts)
              for j, size in enumerate(part) for _ in range(size)]
    matrix = [[6 if i == j else int(l == r or tuple(sorted((l[0], r[0]))) in edges)
               for j, r in enumerate(labels)] for i, l in enumerate(labels)]
    return determinant(matrix), -determinant(
        [row+[1] for row in matrix]+[[1]*len(labels)+[0]])


def representatives(n):
    for i in range(1, (n-3)//2+1):
        for j in range(i, n-i-2):
            for k in range(1, n-i-j-1):
                for l in range(1, n-i-j-k):
                    sizes = i, j, k, l, n-i-j-k-l
                    for row in product(*map(vertices, sizes)):
                        if i < j or (row[0], row[2]) <= (row[1], row[3]):
                            yield row


def check(n):
    chain = lower((a, b) for _, a, b in tails(n))
    counts = [[0]*4 for _ in range(2)]
    best = [(), ()]
    for row in representatives(n):
        (a,x,_), (b,y,_), (c,z,_), (d,u,_), (e,v,_) = row
        A, B, C, D, E = a-x, b-y, c-z, d-u, e-v
        # H-K is the determinant with negative weights on complementary edges.
        bull = roof(C,D,B,A,E,-z,-u,-y,-x,-v,0)[3]
        # Complementary path in order 2,1,4,0,3.
        f = C*B-z*y
        g = E*f-v*y*C
        house = D*(A*g-x*v*f)-u*x*g
        for link, residual in enumerate((bull, house)):
            p, q, s, h = roof(a,b,c,d,e,x,y,z,u,v,link)
            k = h-residual
            if n <= 10:
                assert direct([t[2] for t in row], link) == (h, k)
            if min(p, q, s, h) <= 0:
                counts[link][3] += 1
                continue
            assert k > 0
            counts[link][certify(chain, h, k)] += 1
            best[link] = max(best[link], (4*h-k, row, h, k))
    for link, (score, row, h, k) in enumerate(best):
        assert 2*sum(counts[link]) == fixed(n, (1,)*5)+fixed(n, (2,2,1))
        parts = tuple(t[2] for t in row)
        assert direct(parts, link) == (h, k)
        print(n, ('bull', 'house')[link], *counts[link], score, parts)


if __name__ == "__main__":
    check_templates()
    print("order graph below equal chord infeasible maximum witness")
    for order in range(5, 24):
        check(order)
