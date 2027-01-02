"""OpenAI Codex. Direct slot counts and relay splits at five holes."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product


def audit():
    stats = Counter()
    for b in range(2, 5):
        columns = 'GCD'[:b-1]
        for rows in combinations_with_replacement(range(2**len(columns)), 6):
            counts = [sum((r >> i) & 1 for r in rows) for i in range(len(columns))]
            if not counts[0] or max(counts) > 2:
                continue
            if b < 4:
                assert rows.count(0) >= 6 - 2*len(columns)
                assert rows.count(0) > 4-b
            elif 0 in rows:
                continue
            else:
                assert rows == (1, 1, 2, 2, 4, 4)
            stats[f'{b} empty exits'] += 1

    for first, second in product(permutations(range(4), 2), repeat=2):
        edges = {(i, g) for row in (first, second) for i, g in zip(row, 'GD')}
        if first[0] == second[1]:
            g, d = second[1], first[1]
            assert g in second and d in first
            stats['swaps'] += 1
        else:
            g, d = first[0], second[1]
            stats['direct splits'] += 1
        assert g != d and (g, 'G') in edges and (d, 'D') in edges
        stock = Counter({g: 1, d: 1, 'G': 1, 'D': 1})
        stock.update((g, d, 'G', 'G', 'D', 'D'))
        for relay, gate, exit in [(g, 'G', 'a'), (d, 'D', 'd')]:
            assert stock[relay] == 2
            stock[relay] -= 2
            stock[gate] += 1
            assert stock[gate] == 4
            stock[gate] -= 4
            stock[exit] += 2
            stock[exit] -= 2
            stock['r'] += 1
        assert stock['r'] == 2
    return stats


if __name__ == '__main__':
    assert __debug__
    print(audit())
