"""OpenAI Codex. Five ordinary inputs and one unassisted vacant offer."""
from collections import Counter
from itertools import combinations, product
from prism_double_hub import resolve


def choices(used):
    if len(used) > 1 or 3 in used:
        return [(-1, -1)]
    # An ordinary singleton needs both other exits. Z=3 reaches 0,1 only.
    return [pair for pair in combinations(sorted(set(range(4)) - set(used)), 2)
            if 2 in used + pair]


def audit():
    stats = Counter()
    # Label the two Z exits 0 and 1. By exchanging them, the exceptional
    # ordinary column (single or double) can be named 1 or 2.
    for x in (1, 2):
        y, z = sorted(set(range(3)) - {x})
        for direct in [((y,), (y,), (z,), (z,), (x,), (3,)),
                       ((x,), (x,), (y,), (z,), (y, z), (3,))]:
            for alt in product(*(choices(a) for a in direct)):
                labels = sum(alt, ())
                if 3 not in labels:
                    stats['no Z alternative'] += 1
                    continue
                rows = tuple(a[0] for a in direct) + labels
                obstruction, states = resolve(direct, rows, True)
                assert obstruction is None
                stats['states'] += states
                stats['plain' if len(direct[4]) == 1 else 'mixed'] += 1

    # In the triangle C is the deficient column. Prefixes to Z avoiding
    # A,B may start at a source in any column or at C itself.
    for reached in combinations(range(3), 2):
        for start in range(3):
            stock = Counter([0, 0, 1, 1, 2])
            stock[start] -= 1
            options = []
            for match in reached:
                if not stock[match] or (start == match == 2):
                    continue
                stock[match] -= 1
                for target in (0, 1):
                    if target != match and stock[target] == 2:
                        assert sum(stock.values()) == 3
                        options.append((match, target))
                stock[match] += 1
            assert options
            stats['last source'] += 1
    # Restore the experiment's Z spare by P and transfer W vertically.
    # Stocks on X,Y,W,P,Z,A,B,C after the two moves dominate the base.
    for x in range(4):
        base = [1+2*x, 1+2*(3-x), 1, 1, 1, 0, 0, 1]
        d = [5, 5, 3, 3, 0, 1, 1, 1]
        if any(u>v for u,v in zip(base[:2],d[:2])):
            continue
        for i,j in ((3,4),(2,8),(8,9),(9,10)):
            # Indices 8,9,10 are respectively W,C,c in T.
            if len(d) == 8:
                d.extend([1,1,0])
            assert d[i] >= 2
            d[i] -= 2
            d[j] += 1
        assert d[-1] == 1 and all(u<=v for u,v in zip(base,d))
        stats['restore'] += 1
    # At a or b both arrivals would pass a hole. Price them in pairs.
    for sizes in product(range(1,4),repeat=2):
        if sum(sizes) <= 3:
            assert min(sizes)==1
            stats['base split'] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    counts = audit()
    assert counts == {'states':906,'plain':118,'mixed':58,'last source':9,
                      'no Z alternative':4,'restore':2,'base split':3}
    print(counts)
