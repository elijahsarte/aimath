"""Pool saturated exit sets before solving the remaining matching problem."""

from collections import Counter, defaultdict, deque
from itertools import combinations, combinations_with_replacement, product

from token_matching_checks import compressed_route, parity_optimum


def minimum_cover(neighbors, capacities):
    """Return paid sources, paid exits and a matching witnessing minimum cost.

    Search from all unsaturated sources at once. Each exit has unit
    capacity, so even huge source capacities need no token expansion.
    """
    owner = {}
    used = Counter()
    while True:
        reached = {i: None for i, k in enumerate(capacities) if used[i] < k}
        queue = deque(reached)
        parent = {}
        while queue:
            i = queue.popleft()
            for v in neighbors[i]:
                if v in parent:
                    continue
                parent[v] = i
                if v not in owner:
                    # Reverse ownership along the path to a free source.
                    while True:
                        i = parent[v]
                        owner[v] = i
                        if reached[i] is None:
                            used[i] += 1
                            break
                        v = reached[i]
                    break
                j = owner[v]
                if j not in reached:
                    reached[j] = v
                    queue.append(j)
            else:
                continue
            break
        else:
            return set(range(len(capacities))) - reached.keys(), set(parent), owner


def cover_cost(neighbors, capacities):
    sources, exits, _ = minimum_cover(neighbors, capacities)
    return len(exits) + sum(capacities[i] for i in sources)


def component_bound(mask, stock, outside):
    """First route forced groups, then cover optional arrivals by spare slots."""
    parent = {v: v for v in mask}

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    forced = [(m, k) for m, k in outside if m <= mask]
    optional = [(mask.intersection(m), k) for m, k in outside
                if not m <= mask and not mask.isdisjoint(m)]

    # Preserve parity losses before larger masks connect the blocks.
    # Each root stores width, total stock and a cap on odd exits.
    stats = {v: (1, stock[v], stock[v] % 2) for v in mask}
    for m, k in sorted(forced, key=lambda row: len(row[0])):
        roots = {root(v) for v in m}
        first = min(roots)
        width = mass = bound = 0
        for r in roots:
            w, t, b = stats.pop(r)
            width += w
            mass += t
            bound += b
            parent[r] = first
        mass += k
        bound = min(width, bound + k)
        stats[first] = width, mass, bound - (bound + mass) % 2

    blocks = defaultdict(set)
    rows = defaultdict(list)
    for v in mask:
        blocks[root(v)].add(v)
    for other, k in forced:
        rows[root(next(iter(other)))].append((other, k))

    base, slots = 0, {}
    for r, block in blocks.items():
        even = {v for v in block if stock[v] % 2 == 0}
        initial = len(block) - len(even)
        caps = [k for _, k in rows[r]]
        bound = initial + cover_cost([even.intersection(m) for m, _ in rows[r]], caps)
        bound -= (bound + initial + sum(caps)) % 2
        bound = min(bound, stats[r][2])
        base += bound
        slots[r] = range(len(block) - bound)

    # All slots of one block have identical neighborhoods. An unpaid
    # source forces every slot in each incident block into the cover.
    adj = [{(r, j) for r in {root(v) for v in m} for j in slots[r]}
           for m, _ in optional]
    return base + cover_cost(adj, [k for _, k in optional])


def seeded_bound(mask, stock, outside, limit=None):
    """Exact maximum without a limit, otherwise an upper bound deciding <= limit."""
    vertices = sorted(mask)
    index = {v: i for i, v in enumerate(vertices)}
    width = len(vertices)
    initial = [stock[v] % 2 for v in vertices]
    mass = sum(initial)
    far, edges = [], []
    for other, k in outside:
        inside = mask.intersection(other)
        if not inside or not k:
            continue
        mass += k
        edge = {index[v] for v in inside}
        if not other <= mask:
            edge.add(width)
        edges.append(edge)
        far.append(2 * k)

    def bound(seed):
        score, _ = compressed_route([x + 1 for x in initial] + [seed], far, edges)
        return 2 * score + 1 - seed - mass

    if limit is not None:
        # Make mass + (limit + 1) + seed even to detect a violation.
        return bound((mass + limit + 1) % 2)
    if all(width not in edge for edge in edges):
        return bound(1)  # The isolated escape exit always leaves one singleton.
    return min(bound(0), bound(1))


def exact_odds(mask, stock, outside):
    return seeded_bound(mask, stock, outside)



def odd_bound(mask, stock, groups, tokens, limit=None):
    """Bound final odds. With a limit, stop early on a cheap certificate."""
    even = {v for v in mask if stock[v] % 2 == 0}
    initial = len(mask) - len(even)
    neighbors, capacities = [], []
    touched = set()
    outside = []
    for other, ids in groups.items():
        if other == mask:
            continue
        k = sum(tokens[i] for i in ids)
        outside.append((other, k))
        possible = even.intersection(other)
        if possible:
            touched.update(possible)
            neighbors.append(possible)
            capacities.append(k)
    cheap = initial + min(len(touched), sum(min(k, len(ns)) for k, ns in zip(capacities, neighbors)))
    if limit is not None and cheap <= limit:
        return cheap
    old = initial + cover_cost(neighbors, capacities)
    if (limit is not None and old <= limit) or not any(m < mask for m, _ in outside):
        return old
    bound = min(old, component_bound(mask, stock, outside))
    if limit is not None and bound <= limit:
        return bound
    return min(bound, seeded_bound(mask, stock, outside, limit))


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
            if (total + 1 >= len(mask)
                    or total + 1 >= odd_bound(mask, stock, groups, tokens, total + 1)):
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

    # If there are total+1 odds, the unpaired child may be away from root.
    for root, children, batch, parts in reversed(history):
        pending = iter(batch)
        i, reps = next(pending)
        left = tokens[i]
        for v, block in parts.items():
            if (children[v] + sum(arrivals[w] for w in block)) % 2:
                if not left:
                    item = next(pending, None)
                    if item is None:
                        break
                    i, reps = item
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


def check_bounds():
    """Enumerate all parity outcomes, allowing escape through vertex 3."""
    mask = frozenset(range(3))
    choices = [frozenset(m) for d in range(1, 5)
               for m in combinations(range(4), d) if mask != set(m)]
    tested = improved = 0
    for edges in combinations(choices, 2):
        for tokens in product((1, 2, 3), repeat=2):
            outcomes = {0}
            for m, k in zip(edges, tokens):
                for _ in range(k):
                    outcomes = {x ^ (1 << v) for x in outcomes for v in m}
            groups = {m: [i] for i, m in enumerate(edges)}
            for x in range(8):
                stock = [(x >> i) & 1 for i in range(3)]
                even = {i for i in mask if not stock[i]}
                old = x.bit_count() + cover_cost([even & m for m in edges], tokens)
                exact = max(((x ^ y) & 7).bit_count() for y in outcomes)
                bound = odd_bound(mask, stock, groups, tokens)
                assert exact == bound <= old
                improved += bound < old
                tested += 1
    print(tested, "outside bounds,", improved, "strict improvements")


def check_bridges():
    """Three singleton groups followed by a common bridge on a proper subset."""
    mask = frozenset(range(4))
    edges = [{0}, {1}, {2}, {0, 1, 2}]
    tested = improved = decisions = 0
    for counts in product(range(1, 4), repeat=4):
        outcomes = {0}
        for m, k in zip(edges, counts):
            for _ in range(k):
                outcomes = {x ^ (1 << v) for x in outcomes for v in m}
        for stock in product(range(2), repeat=4):
            x = sum(b << i for i, b in enumerate(stock))
            exact = max((x ^ y).bit_count() for y in outcomes)
            # The singletons cover every initially even bridge exit.
            old = 3 - (3 + sum(stock[:3]) + sum(counts)) % 2 + stock[3]
            bound = component_bound(mask, stock, list(zip(edges, counts)))
            assert bound == exact <= old
            tested += 1
            improved += bound < old
            decisions += bound <= 2 < old
    assert decisions > 0
    print(tested, "bridge cases,", improved, "tighter,", decisions, "new one-token pools")


def check_seeded():
    mask = frozenset(range(4))
    stock = [1, 1, 0, 0]
    rows = [({0}, 1), ({1, 4}, 1), ({0, 1, 2}, 1)]
    assert component_bound(mask, stock, rows) == 3
    groups = {frozenset(m): [i] for i, (m, _) in enumerate(rows)}
    assert odd_bound(mask, stock, groups, [1]*3, 2) == 2
    assert exact_odds(mask, stock, [rows[0], ({1, 4}, 10**100), rows[2]]) == 2

    edges = [{0, 1}, {1, 2}, {0, 3, 4}, {2, 4}]
    tested = 0
    for counts in product(range(4), repeat=4):
        rows = list(zip(edges, counts))
        outcomes = {0}
        for m, k in rows:
            for _ in range(k):
                outcomes = {x ^ (1 << v) for x in outcomes for v in m}
        for x in range(16):
            stock = [6 + ((x >> v) & 1) for v in range(4)]
            exact = max(((x ^ y) & 15).bit_count() for y in outcomes)
            assert exact_odds(mask, stock, rows) == exact
            for limit in (exact - 1, exact):
                cap = seeded_bound(mask, stock, rows, limit)
                assert exact <= cap <= exact + 1
                assert (cap <= limit) == (exact <= limit)
            tested += 1
    print(tested, "crossing and optional batch comparisons")


if __name__ == "__main__":
    check_seeded()
    check_bounds()
    check_bridges()
    # Two independent forced flips, then optional groups sharing one slot.
    assert check([1]*3, [1, 1], [(0, 1, 2), (0, 1)]) == [3, 1, 1]
    assert component_bound(frozenset(range(4)), [1]*4,
                           [(set(m), 1) for m in [(0, 1), (2, 3), (0, 4), (1, 5)]]) == 3
    # Two sources compete for exit 0, one source reaches exits 1 and 2.
    assert check([0]*5, [1]*4, [(0, 1, 2), (0, 3), (0, 4), (1, 2)])[1] == 3
    subsets = [set(m) for d in range(4) for m in combinations(range(3), d)]
    for adj in product(subsets, repeat=3):
        for caps in product((0, 1, 2, 10**100), repeat=3):
            left, right, owner = minimum_cover(adj, caps)
            counts = Counter(owner.values())
            assert all(i in left or ns <= right for i, ns in enumerate(adj))
            assert all(v in adj[i] for v, i in owner.items())
            assert all(counts[i] <= k for i, k in enumerate(caps))
            assert len(owner) == len(right) + sum(caps[i] for i in left)
    # Even root, two odd children, one token. Leave one child odd.
    assert check([0, 3, 5], [1], [(0, 1, 2)]) == [3, 1]
    # A single outside token can touch four even exits but flip only one.
    assert check([1, 0, 0, 0, 0], [1, 1],
                 [(0, 1, 2, 3, 4), (1, 2, 3, 4)]) == [5, 1, 1]
    # Ignoring outside arrivals would incorrectly predict two deliveries.
    assert check([1, 1, 0, 0, 0], [1, 1],
                 [(0, 1, 2), (2, 3, 4)]) == [5, 3]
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
