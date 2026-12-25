"""Shared complete joins of clique unions, with isolated clique components."""
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import prod

from cliques import partitions
from forest import tails
from shared_roots import audit, matrix
from windmill import pair


def joins(n, lower=(2, ()), parts=(), h=1, w=1):
    # w is determinant minus response. Merge all universal vertices.
    if len(parts) >= 2:
        for hub in range(n+1):
            scale = 5**hub
            det = scale*h + hub*scale*w//5
            if det <= 0:
                break
            blocks = parts + (((hub,),) if hub else ())
            yield n-hub, blocks, det, scale*w
    for size in range(lower[0], n+1):
        for p, a, b in tails(size):
            if len(p) < 2 or (size, p) < lower:
                continue
            det = h*(a-b)+w*b
            if det > 0:
                yield from joins(n-size, (size, p), parts+(p,), det, w*(a-b))


@cache
def modules(n):
    return [((parts, rest), h*a, (h-w)*a+h*b)
            for r, parts, h, w in joins(n) for rest, a, b in tails(r)]


def expanded(parts):
    # Expand the rank-one update of diag(M_i-J), even for singular blocks.
    values = [pair(p) for p in parts]
    factors = [a-b for a, b in values]
    exceptional = sum(x <= 0 for x in factors)
    e = sum(b*prod(factors[:i]+factors[i+1:])
            for i, (_, b) in enumerate(values))
    return prod(factors)+e, e, exceptional


@cache
def direct_pair(shared):
    parts, rest = shared
    h, e, exceptional = expanded(parts)
    assert exceptional <= 1 and h > 0
    a, b = pair(rest)
    return h*a, e*a+h*b


def build(k, m, left, right, shared, tail, gap):
    parts, rest = shared
    sizes = sum(parts, ())+rest
    g, labels = matrix(k, m, left, right, sizes, tail, gap)
    start = len(g)-sum(sizes)
    for p in parts:
        end = start+sum(p)
        for i in range(start, end):
            for j in range(end, len(g)-sum(rest)):
                g[i][j] = g[j][i] = 3
        start = end
    return g, labels


def check_cores(n):
    # Enumerate multisets independently, without any prefix pruning.
    retained = {parts for r, parts, _, _ in joins(n) if r == 0}
    rejected = 0
    for sizes in partitions(n, n):
        hub = sizes.count(1)
        if len(sizes)-hub < 2:
            continue
        pools = []
        for size, copies in groupby(reversed(sizes)):
            if size > 1:
                choices = [p for p, _, _ in tails(size) if len(p) > 1]
                pools.append(combinations_with_replacement(choices, len(list(copies))))
        for groups in product(*pools):
            parts = sum(groups, ())+(((hub,),) if hub else ())
            h, _, exceptional = expanded(parts)
            if h > 0 and exceptional <= 1:
                retained.remove(parts)
            else:
                rejected += 1
    assert not retained
    return rejected


def matrix_pair(shared):
    from overlap import determinant

    g, _ = build(1, 1, (1,), (1,), shared, (), 0)
    block = [[(v+1)//4 for v in row[4:]] for row in g[4:]]
    bordered = [row+[1] for row in block]+[[1]*len(block)+[0]]
    return determinant(block), -determinant(bordered)


if __name__ == "__main__":
    assert sum(check_cores(n) for n in range(4, 20)) == 47582
    for n in range(4, 20):
        for shared, h, e in modules(n):
            assert direct_pair(shared) == (h, e)
            if n <= 11:
                assert matrix_pair(shared) == (h, e)
    assert sum(len(modules(n)) for n in range(4, 20)) == 680789
    expected = (
        (11101565, 48278205, 48273403, 2496, [0, 0, 0], 472897743750000000),
        (10409756, 46809973, 46806262, 1782, [1, 3, 1], 470273343750000000),
    )
    for gap, target in enumerate(expected):
        result = audit(gap, modules=modules, module_pair=direct_pair, build=build)
        print(gap, result, flush=True)
        assert result == target
