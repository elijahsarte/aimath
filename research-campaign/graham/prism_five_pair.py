"""OpenAI Codex. Mixed vacant inputs, parity and small cuts."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def assign(stats):
    for tokens in combinations_with_replacement('BYZ', 6):
        if 'Y' not in tokens or 'Z' not in tokens:
            continue
        for other in range(tokens.count('B') + 1):
            a = tokens.count('Z') + other
            b = 6 - a
            if 'B' in tokens and a % 2:
                a += -1 if other else 1
                b = 6 - a
            assert min(a,b) > 0
            assert a % 2 == 0 or 'B' not in tokens
            for i in (0, 1):
                remaining = [a, b]
                remaining[i] -= 1
                assert sum(t//2 for t in remaining) == 2
            take = (1, 1) if a%2 else (2, 0)
            left = [a-take[0], b-take[1]]
            assert min(left) >= 0 and sum(t//2 for t in left) == 2
            if a%2 == 0:
                assert min(a,b) >= 2
            stats['assignments'] += 1

    for gate, clean in product(range(2), repeat=2):
        left = [3, 3]
        left[gate] -= 2
        left[clean] -= 1
        assert max(left) >= 2
        stats['balanced suffixes'] += 1
    for arrivals in product('ab', repeat=3):
        counts = Counter(arrivals)
        counts['a' if counts['a']%2 else 'b'] += 1
        assert sum(n//2 for n in counts.values()) == 2
        stats['three paths'] += 1
    # Majority and minority costs per stage, retaining a possible unused token.
    for stages in [((1, 1), (4, 0)), ((2, 0), (1, 0), (2, 0)),
                   ((2, 0), (0, 1), (2, 0)), ((2, 1), (1, 0), (2, 0)),
                   ((3, 0), (2, 0))]:
        assert all(sum(cost) <= n for cost, n in zip(zip(*stages), (5, 1)))
        stats['asymmetric budgets'] += 1


def cuts(stats):
    # Three transit sites 0,1,2 and terminal 3. Starting injections may
    # coincide. Test the three-path implication for all directed arc sets.
    possible = [(v, w) for v in range(3) for w in range(4) if v != w]
    for mask in range(1 << len(possible)):
        arcs = {edge for i, edge in enumerate(possible) if mask >> i & 1}
        paths = {}
        for x in range(3):
            goals = set()

            def extend(v, used):
                for a, b in arcs:
                    if v != a or b == x or b in used:
                        continue
                    if b == 3:
                        goals.add(used)
                    else:
                        extend(b, used | {b})

            extend(x, frozenset())
            paths[x] = goals
        for row in combinations_with_replacement(range(3), 5):
            # Test every combination of removed injections and transit sites
            # by counting surviving injections after each transit deletion.
            def minimum():
                return min(k + sum(any(not used.intersection(cut)
                                       for used in paths[x]) for x in row)
                           for k in range(3)
                           for cut in combinations(range(3), k))
            if minimum() < 3:
                stats['small cut'] += 1
                continue
            assert any(not (p & q or p & s or q & s)
                       for x, y, z in combinations(row, 3)
                       for p, q, s in product(paths[x], paths[y], paths[z]))
            stats['three injections'] += 1


if __name__ == '__main__':
    assert __debug__
    counts = Counter()
    assign(counts)
    cuts(counts)
    print(counts)
