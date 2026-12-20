"""OpenAI Codex. A single safe final edge in a dense residual graph."""
from collections import Counter
from itertools import combinations


def graphs(size):
    # Missing graphs of maximum degree two are paths and cycles.
    parts = [(m, cyclic) for m in range(1, size+1)
             for cyclic in (False, True) if not cyclic or m >= 3]
    def rec(start, n, holes):
        if not n:
            yield set(combinations(range(size), 2))-holes
            return
        for j in range(start, len(parts)):
            m, cyclic = parts[j]
            if m > n:
                break
            new = {(i, i+1) for i in range(n-m, n-1)}
            if cyclic:
                new.add((n-m, n-1))
            yield from rec(j, n-m, new|holes)
    yield from rec(0, size, set())


def audit():
    c = Counter()
    for n in range(5, 12):
        for edges in graphs(n):
            c['graphs'] += 1
            for final in edges:
                order = [final]
                seen = set(final)
                left = edges-{final}
                while left:
                    layer = {e for e in left if not seen.isdisjoint(e)}
                    assert layer
                    left -= layer
                    order.extend(sorted(layer))
                    seen.update(*layer)
                assert len(order) == len(edges) and set(order) == edges
                later = set()
                for i, e in enumerate(order):
                    assert not i or not later.isdisjoint(e)
                    later.update(e)
                c['orders'] += 1
                c['steps'] += len(order)-1
    for n in range(12, 61):
        k = n-1
        assert n-4 >= 5 and k-8 > 0
        if not n%2:
            assert (n-7+1)//2 >= 3 and k//2 < k-4
        for leaves in range(2, 5):
            for F in (k-1, k):
                E = 2*F-2*n+leaves
                if E < 0:
                    continue
                assert n-2-E-1 >= 5
                if n%2:
                    assert 2*F-k-2-3*E > 0
                    if leaves <= 3:
                        assert k-2-3*E-2 > 0
                else:
                    assert F-2-3*E-2 > 0
                c['profiles'] += 1
    return c


if __name__ == '__main__':
    assert __debug__
    print(audit())
