"""OpenAI Codex. Exact path windows, pair demands, and fan reserve budgets."""
from collections import Counter
from itertools import product


def choose(m, p):
    if m == 2 or p[1]:
        return (0, 1)
    if p[m-2] < 2:
        return (m-2, m-1)
    return (0, 2) if p[2] else (1, 2)


def audit():
    counts = Counter()
    for n in range(20, 41, 2):
        k = n-1
        for m in range(2, n+1):
            if 0 < n-m < 3:
                continue
            holes = [set() for _ in range(n)]
            edges = [(i, i+1) for i in range(m-1)]
            # All other cycles are disjoint from the path. Only degrees matter.
            if n > m:
                edges += [(i, i+1 if i+1 < n else m) for i in range(m, n)]
            for i, j in edges:
                holes[i].add(j)
                holes[j].add(i)
            assert len(edges) == k
            window = sorted({1, 2, m-2} - {0, m-1}) if m >= 3 else []
            for values in product(range(3), repeat=len(window)):
                p = {0: 1, m-1: 0, **dict(zip(window, values))}
                if not 0 <= k-sum(p.values()) <= 2*(n-len(p)):
                    continue
                a, b = choose(m, p)
                core = set(range(n)) - {a, b}
                def special(i):
                    return p[i], len(holes[i])-p[i]
                differences = [x-y for x, y in zip(special(a), special(b))]
                differences += [int(b in holes[i])-int(a in holes[i]) for i in core]
                assert sorted(x for x in differences if x) in ([], [-1, 1])
                marked = sorted(i for i in core if holes[i] & {a, b})
                saturated = [i for i in marked if {a, b} <= holes[i]]
                assert len(marked) <= 2 and len(saturated) <= 1
                if saturated:
                    assert any(min(x,y) >= 1 for x,y in zip(special(a),special(b)))
                    assert k-2*(len(marked)+2) >= 2*3
                    counts['common'] += 1
                counts['windows'] += 1
        for leaves in range(1, n-2):
            loss = int(leaves >= 2)
            ordinary = leaves-1
            # Early marked center, no saturated leaf, extra later edge.
            for first, penalty in ((k-3,loss),(3,0),(4,loss)):
                assert first + ordinary-penalty > ordinary+2
                counts['bounds'] += 1
            # A center seeing the common special either gains two
            # free colors or counts at most one special edge.
            for gain, extra in ((2,2),(0,1)):
                assert 3 + ordinary-loss + gain > ordinary+extra
                counts['bounds'] += 1
    return counts


if __name__ == '__main__':
    assert __debug__
    print(audit())
