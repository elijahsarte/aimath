"""Thin and thick spiders with arbitrary lower-chain substitutions, modulo leg permutations."""
from math import comb

from cographs import certify
from cycle_modules import vertices
from overlap import determinant


def legs(limit, thick=False):
    for n in range(2, limit+1):
        for i in range(1, n):
            for a, b, body in vertices(i):
                for c, f, foot in vertices(n-i):
                    if thick:
                        yield n, (a*c-b*f-b*c, b*c, a*f-b*f, b*f, b*f), (body, foot)
                        continue
                    # Subtract J on the body before taking disjoint sums.
                    yield n, (a*c-b*f-b*c, b*c+a*f-3*b*f, b*c, b*(c-f), b*f), (body, foot)


def counts(limit):
    # [x^n y^k] product_m (1-y x^m)^(-binom(m+1,3))
    table = [[0]*(limit//2+1) for _ in range(limit+1)]
    table[0][0] = 1
    for m in range(2, limit+1):
        types = comb(m+1, 3)
        for n in range(limit, m-1, -1):
            for j in range(1, n//m+1):
                ways = comb(types+j-1, j)
                for k, value in enumerate(table[n-j*m]):
                    if value:
                        table[n][k+j] += ways*value
    return table


def direct(parts, thick=False):
    labels = [(i, side, j) for i, pair in enumerate(parts)
              for side, part in enumerate(pair) for j, size in enumerate(part)
              for _ in range(size)]
    def adjacent(x, y):
        i, s, _ = x
        j, t, _ = y
        return int(x == y or ((i != j if thick else i == j) and s != t) or (i != j and s == t == 0))
    matrix = [[6 if i == j else adjacent(x, y) for j, y in enumerate(labels)]
              for i, x in enumerate(labels)]
    return determinant(matrix), -determinant([row+[1] for row in matrix]+[[1]*len(labels)+[0]])


def scan(limit, thick=False):
    items = list(legs(limit-4, thick))
    chains = [None]+[[(a, b) for a, b, _ in vertices(n)] for n in range(1, limit+1)]
    stats = [[[0, 0, 0, None] for _ in range(limit//2+1)] for _ in chains]
    path = []

    def visit(n, start, state):
        for i in range(start, len(items)):
            m, other, _ = items[i]
            size = n+m
            if size > limit:
                break
            path.append(i)
            k = len(path)
            row = stats[size][k]
            row[0] += 1
            new = None
            if state is not None:
                d, e, r, t, w = state
                a, b, s, u, z = other
                h = d*a
                v = r*a+d*s
                y = e*a+d*b
                cross = t*a+d*u
                q = w*a+d*z+e*s+r*b-2*t*u
                if thick:
                    # b and u here are the leg's bc and bf. The positive
                    # body numerator scales the intermediate foot minor.
                    foot_ok = (d+e+2*t-w)*b > e*u
                    det = h+y+2*cross-q
                    num = y+v+2*cross-q
                else:
                    foot_ok = True
                    det = h+v
                    num = y+q
                if foot_ok and det > 0:
                    new = h, y, v, cross, q
                if new is not None and k >= 3:
                    certify(chains[size], det, num)
                    score = 4*det-num
                    if row[3] is None or score > row[2]:
                        row[2:] = score, (det, num, tuple(path))
            if new is None:
                row[1] += 1
            if size+m <= limit:
                visit(size, i, new)
            path.pop()

    visit(0, 0, (1, 0, 0, 0, 0))
    total = bad = 0
    for n, line in enumerate(counts(limit)):
        for k in range(3, n//2+1):
            seen, failed, best, witness = stats[n][k]
            assert seen == line[k], (n, k, seen, line[k])
            total += seen
            bad += failed
            if witness is None:
                assert failed == seen and thick and k >= 11, (n, k)
                continue
            assert failed < seen and (k < 11 if thick else best > 0)
            d, e, indices = witness
            parts = tuple(items[i][2] for i in indices)
            assert direct(parts, thick) == (d, e) and best == 4*d-e
            if n == limit:
                print(k, seen, failed, best, parts)
    print('total', total, 'infeasible', bad)


if __name__ == '__main__':
    scan(23)
    scan(23, thick=True)
