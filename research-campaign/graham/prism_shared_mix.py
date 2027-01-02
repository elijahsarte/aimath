"""OpenAI Codex. Mixed G, C offers at three empty exits."""
from collections import Counter
from itertools import permutations, product


def move(stock, v, w):
    assert stock[v] >= 2, (stock, v, w)
    stock[v] -= 2
    stock[w] += 1


def transfer(D, T, v):
    assert D[v] >= 2
    D[v] -= 2
    T[v] += 1


def follow(stock, path):
    for v, w in zip(path, path[1:]):
        move(stock, v, w)


def alternatives():
    # Four slots for the union of two packed rows. G may occur once per row.
    for relays in permutations('0123', 2):
        for gates in permutations('GHIJK', 2):
            yield tuple(zip(relays, gates))


def common(first, second, holes, z):
    # Choose the first route avoiding G. Locate its blocker in the other row.
    i = next(i for i, (_, g) in enumerate(first) if g != 'G')
    u = 'ab'[i]
    blocker, = holes.intersection(first[i])
    other, = [row for row in second if blocker in row]
    prefix = other[:other.index(blocker)+1]
    assert 'G' not in prefix
    D = Counter({v: 1 for v in '0123GHIJKxyz'})
    D.update(('y', 'y', z, z))
    D['x'] += 6
    T = Counter({v: 1 for v in '0123GHIJKyz' if v not in holes})
    transfer(D, T, 'y')
    follow(D, (z,) + prefix)
    transfer(D, T, blocker)
    follow(T, ('y',) + first[i] + (u,))
    for _ in range(3):
        move(D, 'x', 'G')
    for _ in range(2):
        move(D, 'G', u)
    transfer(D, T, u)
    move(T, u, 'r')
    assert T['r'] == 1
    return 'relay' if blocker.isdigit() else 'gateway'


def retained(relays, gates):
    # One G input plus three outside offers, allowing arbitrary collisions.
    D = Counter({v: 1 for v in '012GHIJ'})
    D['G'] += 1
    D.update(relays)
    for relay in set(relays):
        while D[relay] >= 2:
            move(D, relay, gates[relays.index(relay)])
    for gate in 'GHIJ':
        while D[gate] >= 2:
            move(D, gate, 'a')
    assert D['a'] >= 2


def at_c(outside):
    # A G donor x blocking a relay at y gives one more input at C.
    D = Counter(x=2, C=1)
    D.update(set(outside))
    D.update(outside*2)
    T = Counter(y=1, C=1)
    transfer(D, T, 'y')
    follow(T, 'yCc')
    follow(D, 'xyC')
    for v in outside[1:]:
        move(D, v, 'C')
    for _ in range(2):
        move(D, 'C', 'c')
    transfer(D, T, 'c')
    move(T, 'c', 'r')
    assert T['r'] == 1


def vacant(d, z, gate):
    # The two-token T start, a clear packed route, and the matching pair.
    D = Counter(y=3, C=1, G=1, H=1, w=1, x=2*d)
    D[z] += 2
    T = Counter(w=1, H=1, G=1)
    transfer(D, T, 'y')
    if z != 'y':
        follow(D, (z, 'C', 'y'))
    transfer(D, T, 'y')
    follow(T, ('y', 'w', gate, 'a'))
    for _ in range(d):
        move(D, 'x', 'G')
    if d == 2:
        D['y'] += 2
        follow(D, ('y', 'w', gate, 'a'))
    for _ in range((1+d)//2):
        move(D, 'G', 'a')
    transfer(D, T, 'a')
    move(T, 'a', 'r')
    assert T['r'] == 1


def audit():
    stats = Counter()
    rows = list(alternatives())
    assert len(rows) == 240
    for first in rows:
        for pair in product(*first):
            holes = set(pair)
            assert len(holes) == 2
            for second in rows:
                if all(holes.intersection(row) for row in second):
                    for z in 'yz':
                        stats[common(first, second, holes, z)] += 1
            stats['blocker choices'] += 1
    for relays in product('012', repeat=3):
        for gates in product('GHIJ', repeat=3):
            retained(relays, gates)
            stats['retained'] += 1
    for tail in product('yzw', repeat=2):
        at_c(('y',) + tail)
        stats['return to C'] += 1
    for z, gate in product('yz', 'GH'):
        vacant(3, z, gate)
        stats['vacant'] += 1
    vacant(2, 'y', 'H')
    stats['vacant'] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    print(audit())
