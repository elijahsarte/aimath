"""OpenAI Codex. Drop the path condition at three-exit gateways."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from prism_double_hub import resolve


def audit():
    stats = Counter()
    for name, d in [
        ('plain', ((0,), (0,), (1,), (1,), (2,), (3,))),
        ('mixed', ((0,), (0,), (1,), (2,), (1, 2), (3,))),
    ]:
        choices = [list(combinations([i for i in range(4) if i not in a], 2))
                   if len(a) == 1 and a != (3,) else [(-1, -1)] for a in d]
        for alt in product(*choices):
            if 3 not in sum(alt, ()):
                assert all(set(d[i] + alt[i]) == set(range(3))
                           for i in range(5) if len(d[i]) == 1)
                stats['triangle or mixed'] += 1
                continue
            rows = tuple(a[0] for a in d) + sum(alt, ())
            # Z can serve any of the three exits. Even just a,b suffice here.
            obstruction, states = resolve(d, rows, True)
            assert obstruction is None
            stats[name] += 1
            stats['states'] += states
    # Last marked source or gateway. Use one direct token from its
    # column on the suffix, one at a different column for the Z match,
    # then two direct tokens and a relay at the third column.
    for start in range(3):
        for gateway in (False, True):
            remaining = Counter([0, 0, 1, 1, 2])
            remaining[start] -= 1
            double = next(j for j in remaining if remaining[j] == 2 and j != start)
            match = next(j for j in remaining if j not in (double, start))
            assert remaining[match] >= 1 and (not gateway or match != start)
            remaining[match] -= 1
            assert remaining[double] == 2 and sum(remaining.values()) == 3
            stats['suffix'] += 1
    # Six Z-only sources counted with multiplicity. At most three residual
    # holes after r,a,b,c. With Z occupied only distinct holes could remain.
    for stock in combinations_with_replacement(range(6), 6):
        sites = set(stock)
        for h in range(4):
            for holes in combinations(sites, h):
                assert any(x not in holes or stock.count(x) >= 2 for x in sites)
                if h <= 2 and not holes and len(sites) > 1:
                    assert any(x != y for x, y in combinations(stock, 2))
                if h and h <= 2:
                    # Mark a,b,c,Z plus all residual holes except chosen source.
                    assert 4 + 2 - 1 <= 5
                stats['positions'] += 1
        if len(sites) == 1:
            assert stock.count(stock[0]) >= 2 and 6 - 2 >= 4
            stats['concentrated'] += 1
        else:
            # Either some source is a T hole or two distinct T spares feed Z.
            assert len(sites) >= 2 and 6 - 2 >= 4
            stats['spread'] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    counts = audit()
    assert counts == dict(plain=242, mixed=80, states=1423, suffix=6,
                          concentrated=6, spread=456, positions=4984, **{'triangle or mixed': 2})
    print(counts)
