"""Compare optimal global and separately rounded packings on six vertices."""
from collections import Counter
from functools import cache
from itertools import combinations


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low


def double_matching(vertices, edges):
    """A matched arc contributes one mask copy, with load at most two."""
    adj = {u: 0 for u in bits(vertices)}
    for edge in edges:
        for u in bits(edge):
            adj[u] |= edge ^ u
    owner = {}

    def augment(u, seen):
        for v in bits(adj[u]):
            if v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = u
                return True
        return False

    for u in adj:
        augment(u, set())
    pack = tuple(u | v for v, u in owner.items())
    assert all(e in edges for e in pack)
    assert all(sum(bool(e & u) for e in pack) <= 2 for u in adj)
    # Exhibit a cover of the bipartite double graph of matching size.
    # For left vertices S omitted from the cover, include all N(S) on the right.
    omitted = vertices
    while True:
        neighbors = 0
        for u in bits(omitted):
            neighbors |= adj[u]
        if (vertices ^ omitted).bit_count() + neighbors.bit_count() == len(pack):
            break
        if not omitted:
            raise AssertionError("no dual witness")
        omitted = (omitted - 1) & vertices
    return len(pack)


@cache
def bounds(vertices, edges):
    global_bound = (double_matching(vertices, edges) + 1) // 2
    best = global_bound
    # A strict gain requires two nontrivial blocks. Anchor the first vertex.
    anchor = vertices & -vertices
    right = vertices ^ anchor
    while right:
        left = vertices ^ right
        if min(left.bit_count(), right.bit_count()) >= 2:
            score = sum(bounds(s, tuple(e for e in edges if e & s == e))[1]
                        for s in (left, right))
            best = max(best, score)
        right = (right - 1) & (vertices ^ anchor)
    return global_bound, best


def run():
    pairs = tuple((1 << i) | (1 << j) for i, j in combinations(range(6), 2))
    covers = sorted(range(64), key=int.bit_count)
    stats = Counter()
    for mask in range(1 << len(pairs)):
        edges = tuple(e for i, e in enumerate(pairs) if mask >> i & 1)
        exact = next(s.bit_count() for s in covers if all(s & e for e in edges))
        single, blocks = bounds(63, edges)
        assert single <= blocks <= exact
        stats[exact - single, exact - blocks] += 1
    assert stats == {(0, 0): 26964, (1, 0): 4105, (1, 1): 1698, (2, 1): 1}
    print(dict(sorted(stats.items())))
    return stats


if __name__ == "__main__":
    run()
