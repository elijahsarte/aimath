"""OpenAI Codex. Three holes and a flexible gateway."""
from itertools import product, combinations, combinations_with_replacement
from collections import Counter


def check(rows, exits):
    def reach(selected, e, spent=None):
        for choices in product(*selected):
            stock = Counter(choices)
            if sum((n + (g != spent)) // 2 for g, n in stock.items()
                   if e in exits[g]) >= 2:
                return True
        return False

    if any(len(set(cs)) == 4 for cs in product(*rows)):
        return 'direct'
    if exits == ('ab',):
        return 'one gateway'
    assert any(g != 0 for r in rows[1:] for g in r)
    # One 0 and a distinct gateway give a six-pebble delivery.
    assert any(set(exits[0]) & set(exits[g]) for r in rows[1:] for g in r if g != 0)
    forced = {g for i in range(4) for g in rows[i]
              if any(reach(rows[:i] + rows[i+1:], e, g) for e in exits[g])}
    holes = {e for e in 'ab' if reach(rows, e)}
    if len(forced) + len(holes) > 4:
        return 'vertical'
    if holes == {'a'}:
        assert forced == {0, 1, 2} and exits == ('ab', 'a', 'a')
        assert rows in [((0,),) * k + ((1, 2),) * (4-k) for k in (1, 2)]
        assert reach(rows[:-1], 'a') and set(sum(rows[:-1], ())) == forced
        return 'three forced'
    assert holes == {'a', 'b'}
    assert all(reach(rows[1:], e) for e in 'ab')
    if forced:
        assert rows == ((0,),) * 3 + ((1,),)
        assert forced == {0, 1} and exits == ('ab', 'ab')
        return 'two forced'
    assert rows[:2] == ((0,),) * 2
    # If the bypass goes through a listed nonzero gateway en route
    # to an occupied exit and we restart there, the remaining rows
    # must still solve without that gateway spare.
    for i in (2,3):
        for g in rows[i]:
            if rows[2] != rows[3]:
                assert any(reach(rows[:i]+rows[i+1:], e, g) for e in 'ab')
            assert all(reach(rows[1:], e, g) for e in exits[g])
    if rows[2] == rows[3]:
        # Use both final tokens together through a single gateway
        # without its spare and match the first gateway.
        assert all(any(e in exits[g] for g in rows[2]) for e in 'ab')
        assert (rows[2], exits) in [((1,), ('ab', 'ab')),
                                    ((1, 2), ('ab', 'a', 'b'))]
        return 'shared'
    assert rows[2:] == ((1, 2), (3, 4)) and exits == ('ab', 'a', 'a', 'b', 'b')
    assert all(reach(rows[1:], e, spent) for e in 'ab' for spent in range(1, 5))
    return 'disjoint'


def audit():
    stats = Counter()
    # n rows offer a single flexible gateway. Label these gateways by
    # decreasing multiplicity. Other rows choose two ordinary gateways.
    for n in range(1, 5):
        for part in combinations_with_replacement(range(n), n):
            flex = max(part) + 1
            if set(part) != set(range(flex)):
                continue
            if any(part.count(i) < part.count(i+1) for i in range(flex-1)):
                continue
            for m in range(2 * (4-n) + 1):
                pairs = list(combinations(range(flex, flex+m), 2))
                for rest in combinations_with_replacement(pairs, 4-n):
                    if len(set(sum(rest, ()))) != m:
                        continue
                    for k in range((m+1)//2, m+1):
                        rows = tuple((i,) for i in part) + rest
                        exits = ('ab',) * flex + ('a',) * k + ('b',) * (m-k)
                        stats[check(rows, exits)] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    actual = audit()
    assert actual == {'direct':250,'vertical':20,'three forced':2,'two forced':1,
                      'shared':2,'disjoint':1,'one gateway':1}
    print(actual)
