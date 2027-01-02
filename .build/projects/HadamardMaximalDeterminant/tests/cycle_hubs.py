"""Clique hub with at least three disjoint rooted cycle arms and a clique tail."""
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt

from connecting_paths import paths, states
from cycles import matrix as cycle
from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD


def merge(p, q):
    a, b, r, x, z = p
    c, f, s, y, w = q
    return a*c, b*c+a*f, r*c+a*s, x*c+a*y, z*c+a*w+r*f+b*s-2*x*y


@cache
def arms(n):
    result = []
    for i in range(4, n+1):
        for ring, *state in states(i):
            if i == n:
                result.append(((ring, ()), tuple(state)))
            else:
                for path, free, *end in paths(n-i, *state):
                    if free == 0:
                        result.append(((ring, path), tuple(end)))
    return sorted(result)


def bundles(left, count, minimum=4, first=0):
    if count == 0:
        yield (), left, (1, 0, 0, 0, 0)
        return
    for size in range(minimum, (left-1)//count+1):
        choices = arms(size)
        for index in range(first if size == minimum else 0, len(choices)):
            arm, state = choices[index]
            for rest, free, other in bundles(left-size, count-1, size, index):
                yield (arm,)+rest, free, merge(state, other)


def scan(n, count):
    for bundle, free, (a, b, r, x, z) in bundles(n, count):
        for m in range(1, free+1):
            h = (5+m)*a-m*r
            if h <= 0:
                break
            core = 4*h-(5+m)*b-m*(a-2*x-z)
            for t, d, e in tails(free-m):
                yield bundle, m, t, 5**(m-1)*(core*d-h*e)


def matrix(bundle, m, tail):
    n = m+sum(tail)+sum(sum(p)+sum(path) for p, path in bundle)
    g = [[-1]*n for _ in range(n)]

    def join(rows, cols):
        for i in rows:
            for j in cols:
                g[i][j] = g[j][i] = 23 if i == j else 3

    hub = range(m)
    join(hub, hub)
    start = m
    for ring, path in bundle:
        end = start+sum(ring)
        for i, row in enumerate(cycle(ring, ()), start):
            g[i][start:end] = row
        root = range(end-ring[-1], end)
        for k in path:
            block = range(end, end+k)
            join(block, block)
            join(root, block)
            root = block
            end += k
        join(root, hub)
        start = end
    for k in tail:
        block = range(start, start+k)
        join(block, block)
        start += k
    return g


def crosscheck(n=16):
    # Cut ordered compositions after the ring, independently of rooted().
    choices = []
    for size in range(4, n-8):
        for mask in range(1 << (size-1)):
            cuts = [0]+[i for i in range(1, size) if mask >> (i-1) & 1]+[size]
            blocks = tuple(b-a for a, b in zip(cuts, cuts[1:]))
            for end in range(4, len(blocks)+1):
                ring = blocks[:end]
                if ring[:-1] <= ring[-2::-1]:
                    choices.append((size, (ring, blocks[end:])))
    expected = set()
    for triple in combinations_with_replacement(sorted(choices), 3):
        free = n-sum(size for size, _ in triple)
        for m in range(1, free+1):
            for t, _, _ in tails(free-m):
                expected.add((tuple(arm for _, arm in triple), m, t))
    for bundle, m, t, score in scan(n, 3):
        expected.remove((bundle, m, t))
        assert determinant(matrix(bundle, m, t)) == score*4**(n-1)
    assert not expected


def verify():
    crosscheck()
    expected = {3: [4117255, 324578], 4: [30252, 1059], 5: [46, 0]}
    print("Arms, positive shifted, above record, no column, fixed product, modular")
    for count in range(3, 6):
        totals = [0]*5
        for bundle, m, t, score in scan(23, count):
            totals[0] += 1
            if score > (RECORD >> 22)**2:
                totals[1] += 1
                if isqrt(score)**2 == score:
                    g = matrix(bundle, m, t)
                    assert determinant(g) == score << 44
                    totals[2+check(g, score << 44)] += 1
        assert totals == expected[count]+[0]*3, totals
        print(count, *totals, flush=True)


if __name__ == "__main__":
    verify()
