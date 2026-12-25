"""Exact inward pebbling via maximum cardinality matching. Standard library only."""

from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, product

from exit_quota_checks import replay, route


def maximum_matching(adj):
    """Edmonds' alternating tree search on a simple undirected graph."""
    n = len(adj)
    mate = [-1] * n

    def augment(root):
        parent = [-1] * n
        base = list(range(n))
        outer = {root}
        queue = deque([root])

        def ancestors(v):
            while True:
                v = base[v]
                yield v
                if mate[v] == -1:
                    return
                v = parent[mate[v]]

        def mark(v, other, top, cycle):
            while base[v] != top:
                cycle.update((base[v], base[mate[v]]))
                parent[v] = other
                other = mate[v]
                v = parent[other]

        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if base[v] == base[w] or mate[v] == w:
                    continue
                if w in outer:
                    path = set(ancestors(v))
                    top = next(x for x in ancestors(w) if x in path)
                    cycle = set()
                    mark(v, w, top, cycle)
                    mark(w, v, top, cycle)
                    for i in range(n):
                        if base[i] in cycle:
                            base[i] = top
                            if i not in outer:
                                outer.add(i)
                                queue.append(i)
                elif parent[w] == -1:
                    parent[w] = v
                    if mate[w] == -1:
                        while w != -1:
                            v = parent[w]
                            mate[w], mate[v], w = v, w, mate[v]
                        return
                    outer.add(mate[w])
                    queue.append(mate[w])

    for i in range(n):
        if mate[i] == -1:
            augment(i)
    return mate


def compressed_route(mid, far, exits):
    """Return optimal output and a destination Counter per far pile."""
    if any(x < 0 for x in mid):
        raise ValueError("negative middle pile")
    masks, batches = [], []
    bonus = 0
    for x, edge in zip(far, exits, strict=True):
        mask = frozenset(edge)
        if x < 0 or not mask or not mask.issubset(range(len(mid))):
            raise ValueError("invalid far pile or exits")
        n = x // 2
        removed = max(0, (n - len(mask) + 1) // 2)
        keep = n - 2 * removed
        batches.append((len(masks), keep, removed, min(mask)))
        masks.extend([mask] * keep)
        bonus += removed
    count = len(masks)
    masks.extend(frozenset([i]) for i, x in enumerate(mid) if x % 2)
    adj = [[] for _ in masks]
    for i, j in combinations(range(len(masks)), 2):
        if not masks[i].isdisjoint(masks[j]):
            adj[i].append(j)
            adj[j].append(i)
    mate = maximum_matching(adj)
    schedule = [min(masks[i] & masks[j]) if j >= 0 else min(masks[i])
                for i, j in enumerate(mate[:count])]
    plans = []
    for start, keep, removed, dest in batches:
        plan = Counter(schedule[start:start + keep])
        if removed:
            plan[dest] += 2 * removed
        plans.append(plan)
    score = bonus + sum(x // 2 for x in mid) + sum(i < j for i, j in enumerate(mate))
    return score, plans


def optimal_route(mid, far, exits):
    """Expand the compressed certificate for callers expecting one exit per pair."""
    score, plans = compressed_route(mid, far, exits)
    return score, [v for plan in plans for v in plan.elements()]


def check_batches():
    edges = [(0,), (0, 1), (1, 2), (0, 1, 2)]
    tested = 0
    for a, b in product(edges, repeat=2):
        for n, m in product(range(7), repeat=2):
            # Enumerate destination multisets independently of compression.
            choices = product(combinations_with_replacement(a, n),
                              combinations_with_replacement(b, m))
            arrivals = {tuple((x + y).count(i) for i in range(3)) for x, y in choices}
            for mid in product((2, 3), repeat=3):
                far = (2*n+1, 2*m)
                score, path = optimal_route(mid, far, (a, b))
                assert replay(mid, far, (a, b), path) == score
                assert score == max(sum((u+v)//2 for u, v in zip(mid, row))
                                    for row in arrivals)
                tested += 1
    big = 10**100
    score, plans = compressed_route((1, 1), (4*big,), ((0, 1),))
    assert score == big + 1 and plans == [Counter({0: 2*big-1, 1: 1})]
    print(tested, "two-pile compression checks and a 101-digit pile")


def parity_optimum(mid, tokens, exits):
    """Small-instance oracle independent of matching and compression."""
    states = {sum((v % 2) << i for i, v in enumerate(mid))}
    for n, mask in zip(tokens, exits, strict=True):
        for _ in range(n):
            states = {state ^ (1 << i) for state in states for i in mask}
    return (sum(mid) + sum(tokens) - min(map(int.bit_count, states))) // 2


def check_composition():
    masks = [e for d in range(1, 4) for e in combinations(range(3), d)]
    tested = 0
    for edges in combinations_with_replacement(masks, 3):
        for tokens in product((0, 2, 5, 6), repeat=3):
            far = tuple(2*n + 1 for n in tokens)
            credits = [max(0, (n + 1 - len(m)) // 2)
                       for n, m in zip(tokens, edges)]
            kept = tuple(n - 2*k for n, k in zip(tokens, credits))
            for mid in product((2, 3), repeat=3):
                best = parity_optimum(mid, tokens, edges)
                assert best == sum(credits) + parity_optimum(mid, kept, edges)
                score, plans = compressed_route(mid, far, edges)
                stock = list(mid)
                for n, mask, plan in zip(tokens, edges, plans, strict=True):
                    assert plan.total() == n and set(plan) <= set(mask)
                    for i, count in plan.items():
                        assert count >= 0
                        stock[i] += count
                assert best == score == sum(v // 2 for v in stock)
                tested += 1
    print(tested, "three-pile parity and certificate checks")


def check_matching():
    def brute(vertices):
        if not vertices:
            return 0
        i = min(vertices)
        rest = vertices - {i}
        return max([brute(rest)] + [1 + brute(rest - {j}) for j in adj[i] if j in rest])

    edges = list(combinations(range(6), 2))
    for bits in range(1 << len(edges)):
        adj = [[] for _ in range(6)]
        for k, (i, j) in enumerate(edges):
            if bits >> k & 1:
                adj[i].append(j)
                adj[j].append(i)
        mate = maximum_matching(adj)
        assert all(j == -1 or (j in adj[i] and mate[j] == i) for i, j in enumerate(mate))
        assert sum(i < j for i, j in enumerate(mate)) == brute(set(range(6)))


def width_bound(h, widths):
    """Minimum pairs forced by the capped inequalities, including singletons."""
    space = h
    for i, width in enumerate(sorted(widths)):
        if width > space:
            return (len(widths) - i + 1) // 2
        space -= width
    return 0


def check_widths():
    # Three full masks and one singleton force two pairs even with four exits.
    assert width_bound(4, [1, 4, 4, 4]) == 2
    tested = improved = 0
    for h in range(1, 7):
        for n in range(9):
            for widths in combinations_with_replacement(range(1, h+1), n):
                bound = width_bound(h, widths)
                caps = [(sum(min(d, w) for w in widths) - h + 2*d - 1) // (2*d)
                        for d in range(1, h+1)]
                assert bound == max(0, *caps)
                if widths:
                    improved += bound > max(0, caps[widths[0]-1])
                tested += 1
    print(tested, "width profiles,", improved, "strict gains over minimum cap")


def check_routes():
    masks = [e for d in range(1, 4) for e in combinations(range(3), d)]
    tested = gaps = 0
    for n in range(5):
        for edges in combinations_with_replacement(masks, n):
            far = (2,) * n
            for mid in product((0, 1), repeat=3):
                score, path = optimal_route(mid, far, edges)
                assert replay(mid, far, edges, path) == score
                assert score == max(replay(mid, far, edges, p) for p in product(*edges))
                widths = [1]*sum(mid) + list(map(len, edges))
                assert width_bound(len(mid), widths) <= score
                if edges and min(map(len, edges)) >= 2:
                    d = min(map(len, edges))
                    assert sum(mid) + 2*n <= len(mid) + max(2*score, 4*score+2-d)
                approx = max(replay(mid, far, edges, p) for p in route(mid, far, edges))
                gaps += approx < score
                tested += 1
    assert optimal_route((2, 3), (7,), ((0, 1),))[0] == 4
    print(tested, "instances,", gaps, "strict improvements over both schedules")


if __name__ == "__main__":
    check_widths()
    check_matching()
    check_routes()
    check_batches()
    check_composition()
