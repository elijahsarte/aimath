"""OpenAI Codex. Exact deficits and fan tests for the odd-shore argument."""
from collections import Counter
from itertools import product


def partitions(n, cap):
    if not n:
        yield ()
    for d in range(min(cap, n), 0, -1):
        for rest in partitions(n-d, d):
            yield (d,) + rest


def pairing(ds, force):
    rem = list(ds)
    pairs = []
    if force:
        assert rem[-2:] == [1, 1]
        pairs.append((len(rem)-2, len(rem)-1))
        rem[-2:] = [0, 0]
    while any(rem):
        assert 2*max(rem) <= sum(rem)
        i, j = sorted(range(len(rem)), key=rem.__getitem__, reverse=True)[:2]
        assert rem[j] > 0 and i != j
        rem[i] -= 1
        rem[j] -= 1
        pairs.append((i, j))
    incidence = Counter(v for e in pairs for v in e)
    assert tuple(incidence[i] for i in range(len(ds))) == ds
    return pairs


def audit():
    c = Counter()
    for L in range(2, 15):
        for ds in partitions(2*L, L-1):
            for force in range(1 + int(ds[-2:] == (1, 1))):
                pairs = pairing(ds, force)
                assert len(pairs) == L
                c['forced' if force else 'free'] += 1
    for k in range(20, 101, 2):
        n = k+1
        for s in range(4, k, 2):
            assert s*(s-1)+2*k <= k*s
            c['smaller'] += 1
        for F in range(k//2, k+1):
            L = F-k//2
            for J in range(k-F+1):
                ports_U = k-F-J
                assert k-ports_U >= F >= L
                c['extras'] += 1
            for leaves in range(0, 5):
                excess = 2*F-2*n+leaves
                if excess < 0:
                    continue
                assert leaves >= 2
                if leaves == 2:
                    assert F == k and excess == 0
                if leaves <= 3:
                    assert k-2-3*excess-2 >= 6
                assert 2*L-2-3*excess >= 6
                c['low'] += 1
        for l in range(1, n):
            if l >= 2:
                if 3+2*(l-2) <= l+1:
                    assert l == 2
                    for ports, to_z in product(range(2), repeat=2):
                        assert ports+to_z < 3
                    c['short fan'] += 1
            assert 4+max(l-2, 0) > l-1+2
            assert 3+max(l-2, 0) > l-1+1
            c['fan'] += 2
    # F=k, the bipartite central-pair obstructions. Two vertices
    # in U cannot exhaust 2L. A mixed pair has disjoint outside stars.
    for k in range(20, 101, 2):
        for a in range(k+1):
            b = k-a
            assert max(a, b) >= k//2
            assert a+b > (k+1)-2
            c['cover'] += 1
    # In a path on an odd number of vertices the endpoint types agree.
    for m in range(3, 24, 2):
        for start in (0, 1):
            types = [(start+i)%2 for i in range(m)]
            assert types[0] == types[-1]
            c['path'] += 1
    return c


if __name__ == '__main__':
    assert __debug__
    print(audit())
