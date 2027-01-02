"""Unlabelled thick spiders with arbitrary clique-union feet."""
from math import comb

from cliques import partitions
from thick_rank_two import full_matrix, rank_two
from windmill import pair


def scan(n):
    # At least two other legs, each consuming two vertices.
    types = [(size, b, foot, (b, *pair(foot)))
             for size in range(2, n-3)
             for b in range(1, size)
             for foot in partitions(size-b, size-b)]
    stack = []

    def visit(left, start):
        if not left:
            if len(stack) >= 3:
                yield tuple(stack)
            return
        for j in range(start, len(types)):
            size = types[j][0]
            if size * max(1, 3-len(stack)) > left:
                break
            if size < left < 2*size:
                continue
            stack.append(types[j])
            yield from visit(left-size, j)
            stack.pop()

    for legs in visit(n, 0):
        profiles = [leg[3] for leg in legs]
        (value, pd), bad = rank_two(profiles, 4)
        yield value, pd, bad, legs


def count(n):
    """Coefficient of x^n y^k in the multiset generating function."""
    parts = [1] + [0]*n
    for j in range(1, n+1):
        for m in range(j, n+1):
            parts[m] += parts[m-j]
    table = {(0, 0): 1}
    for size in range(2, n+1):
        colors = sum(parts[1:size])
        for (m, k), ways in list(table.items()):
            for r in range(1, (n-m)//size+1):
                key = m+r*size, k+r
                table[key] = table.get(key, 0) + ways*comb(colors+r-1, r)
    return sum(v for (m, k), v in table.items() if m == n and k >= 3)


def matrix(parts):
    labels = [i for i, size in enumerate(parts) for _ in range(size)]
    return [[6 if i == j else int(x == y) for j, y in enumerate(labels)]
            for i, x in enumerate(labels)]


def audit():
    n = 23
    total = feasible = exceptional = 0
    best = {}
    for value, pd, bad, legs in scan(n):
        total += 1
        if pd:
            feasible += 1
            exceptional += bool(bad)
            k = len(legs)
            if k not in best or value > best[k][0]:
                best[k] = value, tuple((b, foot) for _, b, foot, _ in legs)
    assert total == count(n)
    assert (total, feasible, exceptional) == (2171358, 1289326, 72975)
    assert sorted(best) == list(range(3, 10))
    assert max(best.values())[0] == 308646392822265625
    print(total, feasible, exceptional)
    for k, result in sorted(best.items()):
        value, legs = result
        assert full_matrix([(b, matrix(foot)) for b, foot in legs], 4) == (value, True)
        print(k, result)


if __name__ == '__main__':
    audit()
