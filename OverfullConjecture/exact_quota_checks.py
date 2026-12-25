"""Exact internal-edge quota deletion and independent matching replay."""
from functools import cache
from itertools import combinations

from quota_checks import matchings


def counterexample(full, edges, sources, target):
    """Return a violating matching, or None if the implication holds."""
    t, demand = target
    if demand == 0:
        return None
    masks = tuple(sources)

    @cache
    def search(free, needs, budget):
        if not any(needs):
            return ()
        if any(2*q > (s & free).bit_count() for s, q in zip(masks, needs)):
            return None
        for e in edges:
            cost = int(e & t == e)
            if cost > budget or e & free != e:
                continue
            rest = tuple(max(0, q - (s & e == e)) for s, q in zip(masks, needs))
            if rest == needs:
                continue
            tail = search(free ^ e, rest, budget - cost)
            if tail is not None:
                return (e,) + tail
        return None

    return search(full, tuple(sources.values()), demand - 1)


def meets(m, rows):
    return all(sum(e & s == e for e in m) >= q for s, q in rows.items())


def audit(n):
    full = (1 << n) - 1
    pairs = [1 << i | 1 << j for i, j in combinations(range(n), 2)]
    inside = [sum(1 << i for i, e in enumerate(pairs) if e & s == e)
              for s in range(full + 1)]
    graphs = tested = removed = 0
    for graph in range(1 << len(pairs)):
        k = max((graph & ~inside[full ^ (1 << i)]).bit_count() for i in range(n))
        if 3*k <= n:
            continue
        rows = {}
        for s, mask in enumerate(inside):
            half = s.bit_count() // 2
            q = (graph & mask).bit_count() - (k-1)*half
            if q > half:
                break
            if q > 0:
                rows[s] = q
        else:
            graphs += 1
            edges = [e for i, e in enumerate(pairs) if graph >> i & 1]
            ms = list(matchings([(None, None, e) for e in edges]))
            kept = rows.copy()
            for t, q in rows.items():
                tested += 1
                del kept[t]
                witness = counterexample(full, edges, kept, (t, q))
                bad = [m for m in ms if meets(m, kept) and not meets(m, {t: q})]
                if witness is None:
                    assert not bad
                    removed += 1
                else:
                    assert tuple(sorted(witness, key=edges.index)) in bad
                    kept[t] = q
            assert all(meets(m, kept) == meets(m, rows) for m in ms)
    return graphs, tested, removed


def separation():
    # Two alternating perfect matchings average to a fractional witness.
    cycle = [1 << i | 1 << ((i+1) % 8) for i in range(8)]
    chord = 9
    edges = cycle + [chord]
    rows = {255: 4, 0b00110011: 1, 0b01100110: 1}
    assert counterexample(255, edges, rows, (chord, 1)) is None
    assert meets((chord, cycle[1], cycle[4], cycle[6]), rows)
    for s, q in rows.items():
        assert sum(e & s == e for e in cycle) == 2*q
    assert all(e != chord for e in cycle)


if __name__ == '__main__':
    separation()
    for order in (5, 6):
        print(order, audit(order))
