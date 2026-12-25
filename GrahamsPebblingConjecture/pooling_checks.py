"""Pool saturated exit sets before solving the remaining matching problem."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from token_matching_checks import compressed_route, parity_optimum


def pooled_route(mid, far, exits):
    """Return score, original exit counters, and successive quotient sizes."""
    stock = dict(enumerate(mid))
    if any(x < 0 for x in mid):
        raise ValueError("negative stock")
    tokens, active, plans = [], {}, []
    for i, (x, mask) in enumerate(zip(far, exits, strict=True)):
        reps = {v: v for v in mask}
        if x < 0 or not reps or not reps.keys() <= stock.keys():
            raise ValueError("invalid pile")
        tokens.append(x // 2)
        plans.append(Counter())
        if x >= 2:
            active[i] = reps

    members = {v: {v} for v in stock}
    history = []
    sizes = [len(stock)]
    while active:
        groups = defaultdict(list)
        for i, reps in active.items():
            groups[frozenset(reps)].append(i)
        for mask, ids in groups.items():
            total = sum(tokens[i] for i in ids)
            if total >= len(mask) - 1:
                break
        else:
            break

        # Retain one legal original representative per pile and live block.
        root = min(mask)
        children = {v: stock.pop(v) for v in sorted(mask)}
        batch = [(i, active.pop(i)) for i in ids]
        parts = {v: members.pop(v) for v in children if v != root}
        members[root].update(*parts.values())
        history.append((root, children, batch, parts))
        stock[root] = sum(children.values()) + total
        for reps in active.values():
            touched = mask.intersection(reps)
            if touched:
                dest = reps[min(touched)]
                for v in touched:
                    del reps[v]
                reps[root] = dest
        sizes.append(len(stock))

    live = list(stock)
    index = {v: j for j, v in enumerate(live)}
    score, residual = compressed_route(
        list(stock.values()), [2*tokens[i] for i in active],
        [[index[v] for v in reps] for reps in active.values()])
    # Outside arrivals must be localized before splitting a pooled block.
    arrivals = Counter()

    def send(i, dest, count):
        if count:
            plans[i][dest] += count
            arrivals[dest] += count

    for (i, reps), plan in zip(active.items(), residual, strict=True):
        for j, count in plan.items():
            send(i, reps[live[j]], count)

    # Pay one token per odd non-root child, then dump the rest at root.
    for root, children, batch, parts in reversed(history):
        pending = iter(batch)
        i, reps = next(pending)
        left = tokens[i]
        for v, block in parts.items():
            if (children[v] + sum(arrivals[w] for w in block)) % 2:
                if not left:
                    i, reps = next(pending)
                    left = tokens[i]
                send(i, reps[v], 1)
                left -= 1
        send(i, reps[root], left)
        for i, reps in pending:
            send(i, reps[root], tokens[i])
    return score, plans, sizes


def check(mid, tokens, masks, expected=None):
    far = [2*n + 1 for n in tokens]
    score, plans, sizes = pooled_route(mid, far, masks)
    stock = list(mid)
    for n, mask, plan in zip(tokens, masks, plans, strict=True):
        assert plan.total() == n and set(plan) <= set(mask)
        for v, count in plan.items():
            assert count > 0
            stock[v] += count
    if expected is None:
        expected = parity_optimum(mid, tokens, masks)
    assert score == expected == sum(x // 2 for x in stock)
    return sizes


if __name__ == "__main__":
    masks = [m for d in range(1, 5) for m in combinations(range(4), d)]
    tested = 0
    for edges in combinations_with_replacement(masks, 3):
        for mid in product(range(2), repeat=4):
            for tokens in [(1, 1, 1), (1, 2, 3), (2, 1, 1), (0, 1, 2)]:
                check(mid, tokens, edges)
                tested += 1
    # A merge creates equal masks, then their joint capacity triggers pooling.
    assert check([1]*4, [1]*3, [(0, 1), (0, 2, 3), (1, 2, 3)]) == [4, 3, 1]
    # Three odd quotient stocks and one token leave two odds.
    big = 10**100
    assert check([1]*5, [big, 1], [(0, 1, 2), (2, 3, 4)], (big+4)//2) == [5, 3]
    print(tested, "parity comparisons plus cascade and large-count checks")
