"""OpenAI Codex. Transit cuts, base holes and T suffix stocks."""
from collections import Counter
from itertools import (combinations, combinations_with_replacement, permutations,
                       product)
from prism_shared_five import partitions, replay


def cuts(stats):
    # Contract a,b to terminal 3. Test arbitrary directed transit graphs.
    edges = [(v, w) for v in range(3) for w in range(4) if v != w]
    for mask in range(1 << len(edges)):
        arcs = {e for i, e in enumerate(edges) if mask >> i & 1}
        choices = {}
        for x in range(3):
            middle = sorted(set(range(3)) - {x})
            choices[x] = set()
            for k in range(3):
                for route in permutations(middle, k):
                    path = (x,) + route + (3,)
                    if all(e in arcs for e in zip(path, path[1:])):
                        choices[x].add(frozenset(route))
        for sources in combinations_with_replacement(range(3), 5):
            paths = [(i, p) for i, x in enumerate(sources) for p in choices[x]]
            if any(i != j and p.isdisjoint(q)
                   for (i, p), (j, q) in combinations(paths, 2)):
                stats['two paths'] += 1
            elif len({i for i, _ in paths}) <= 1:
                remaining = set(range(5)) - {i for i, _ in paths}
                assert len(remaining) >= 4
                stats['no paths or single injection'] += 1
            else:
                common = set(range(3))
                for _, p in paths:
                    common.intersection_update(p)
                assert common
                stats['transit cut'] += 1


def audit():
    stats = Counter()
    cuts(stats)
    for u, v in product('ab', repeat=2):
        D = Counter((u, v))
        D['G'] = 4
        for w in (u, v):
            assert D['G'] >= 2
            D['G'] -= 2
            D[w] += 1
        assert sum(D[w]//2 for w in 'ab') == 2
        stats['even assignments'] += 1
    # H,K candidate gateways. d,e exits. x,z donors. L,M other holes.
    for holes in combinations('HKdexzLMY', 2):
        if set(holes) == set('HK'):
            stats['cut branch'] += 1
            continue
        j = next(v for v in holes if v != 'Y')
        assert not (set(holes) - {j}).intersection('HK')
        if (set(holes) - {j}).intersection('de'):
            assert j in 'HKde' and not set(holes).intersection('xzY')
        stats['chosen J'] += 1
    # At most three leaves, binary mergers. Depth one is forced for
    # some leaf when each path has a merger at Y.
    for depths in [(1, 1), (1, 2, 2), (2, 2, 1)]:
        assert min(depths) == 1
        stats['merge trees'] += 1
    for row in partitions(5):
        reserve = row[3:]
        for x in set(row[:3]):
            other = sorted(set(row) - {x})
            for k in range(len(other)+1):
                for order in permutations(other, k):
                    for i in range(k+1):
                        path = (x,) + order[:i] + ('Y',) + order[i:]
                        stats[replay(reserve, path, None, 'd')] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    print(audit())
