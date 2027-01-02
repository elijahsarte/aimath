"""Exact labeled census at target zero. No graph library required."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def configurations(n, total):
    if n == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in configurations(n - 1, total - i):
            yield (i,) + rest


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [set() for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        yield adj


def classify(adj):
    far = set(range(1, len(adj))) - adj[0]
    ways = {i: adj[i] & adj[0] for i in far}
    if not all(ways.values()):
        return None
    groups = {}
    for i, options in ways.items():
        if len(options) == 1:
            groups.setdefault(min(options), set()).add(i)
    if not groups:
        return 'double', 0
    if all(any(len(adj[i]) == 1 for i in group) for group in groups.values()):
        return 'leaf', len(groups)
    if all(all(adj[i] <= group | {u} for i in group)
           for u, group in groups.items()):
        return 'exit', len(groups)
    return 'cross', len(groups)


def canonical(adj):
    # Permute only within the two distance classes.
    n = len(adj)
    near = adj[0]
    far = set(range(1, n)) - near
    return min(tuple(sum(1 << j for j, w in enumerate(order) if w in adj[v])
                     for v in order)
               for a, b in product(permutations(near), permutations(far))
               for order in [(0,) + a + b])


@cache
def threshold(key, extra):
    n = len(key)
    @cache
    def wins(c):
        if c[0]:
            return True
        for i, x in enumerate(c):
            if x >= 2:
                for j in range(n):
                    if key[i] >> j & 1:
                        nxt = list(c)
                        nxt[i] -= 2
                        nxt[j] += 1
                        if wins(tuple(nxt)):
                            return True
        return False
    for m in range(n, n + extra + 1):
        if all(wins((0,) + c) for c in configurations(n - 1, m)):
            wins.cache_clear()
            return m
    raise AssertionError(key)


def census(n):
    stats = Counter()
    examples = {}
    for adj in graphs(n):
        result = classify(adj)
        if result is None:
            continue
        kind, extra = result
        key = canonical(adj)
        gap = n + extra - threshold(key, extra)
        if kind != 'cross' and gap:
            raise AssertionError(key)
        stats[kind, gap] += 1
        if gap:
            examples.setdefault(gap, key)
    return dict(sorted(stats.items())), examples


if __name__ == '__main__':
    results = {}
    for order in range(2, 7):
        results[order], examples = census(order)
        print(order, results[order], examples, flush=True)
    expected = [
        (1, 0, 0, 0, 0), (2, 2, 0, 0, 0), (14, 15, 3, 0, 0),
        (216, 208, 40, 48, 24), (7264, 5035, 845, 3960, 1200),
    ]
    columns = [('double', 0), ('leaf', 0), ('exit', 0), ('cross', 1), ('cross', 2)]
    for n, row in enumerate(expected, 2):
        if results[n] != {k: v for k, v in zip(columns, row, strict=True) if v}:
            raise AssertionError(n)
