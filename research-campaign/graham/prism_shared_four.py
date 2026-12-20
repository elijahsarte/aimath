"""OpenAI Codex. Contracted first exits with one token outside G."""
from collections import Counter
from itertools import combinations, permutations


def replay(path, holes, near, base=False):
    # Four direct pairs at x model dispatch from arbitrary direct sources.
    # Other spare-only transit sites are represented by H and W.
    D = Counter({v: 1 for v in 'xyGCHWd'})
    D['x'] += 8
    outside = 'C' if near else 'y'
    D[outside] += 2
    T = Counter({v: 1 for v in 'xyGCHWabcd' if v not in holes})
    edges = set(zip(path, path[1:]))
    edges |= set(zip('xGGyCabcd', 'GabCcrrrr'))
    u = path[-1]

    def send(stock, v, w):
        assert stock[v] >= 2 and (v, w) in edges
        stock[v] -= 2
        stock[w] += 1

    def transfer(v):
        assert D[v] >= 2
        D[v] -= 2
        T[v] += 1

    def match(exit):
        for _ in range(3):
            send(D, 'x', 'G')
        for _ in range(2):
            send(D, 'G', exit)

    if base and (u not in holes or u == 'c'):
        # The base ancestry in D supplies a pair, disjoint from y's token.
        D = Counter({u: 2, 'y': 2})
        transfer(u)
        if u == 'c':
            transfer('y')
            send(T, 'y', 'C')
            send(T, 'C', 'c')
        send(T, u, 'r')
        assert T['r'] == 1
        return 'base replay'

    v = path[-2]
    for p, q in zip(path[:-2], path[1:-1]):
        send(D, p, q)
    if u == 'd' and 'G' in path:
        send(D, v, u)
        transfer(u)
        send(T, u, 'r')
        case = 'occupied transfer'
    elif u == 'd' or (u == 'c' and 'G' not in path and
                      (near or 'C' not in path)):
        send(D, v, u)
        if u == 'c':
            if not near:
                send(D, 'y', 'C')
            send(D, 'C', u)
        send(D, u, 'r')
        match('a')
        send(D, 'a', 'r')
        transfer('r')
        case = 'double ' + u
    else:
        transfer(v)
        case = 'gateway ' + u
        if v in holes:
            assert u == 'c' and v == 'C' and not near, (path,holes,near,base)
            transfer('y')
            send(T, 'y', 'C')
            case = 'vertical at y'
        send(T, v, u)
        if u in 'ab':
            match(u)
            transfer(u)
        send(T, u, 'r')
    assert T['r'] == 1
    return case


def audit():
    stats = Counter()
    for near in (False, True):
        for extra in combinations('xyGCHWcd123', 3):
            # Digits denote additional holes off the path and chosen sites.
            holes = set('rab') | set(extra)
            if not holes.intersection('xG'):
                continue
            if not near and not holes.intersection('cC'):
                continue
            marks = (holes - set('rx')) | {'G'}
            if not near and 'y' in marks:
                marks.remove('y')
                marks.add('C' if 'c' in holes else 'c')
            assert len(marks) <= 5
            base = not near and 'c' in holes and not holes.intersection('yC')
            if base:
                j, = holes - set('rabc') - {'G' if 'G' in holes else 'x'}
            stats['profiles'] += 1
            for length in range(1, 6):
                for order in permutations('yGCHW', length):
                    if not near and order[-1] == 'y':
                        continue
                    for u in 'abcd':
                        if order[-1] == 'G' and u in 'cd':
                            continue
                        path = ('x',) + order + (u,)
                        if base:
                            if {j, 'G'}.intersection(order):
                                continue
                        elif len(marks.intersection(path)) > 1:
                            continue
                        stats[replay(path, holes, near, base)] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    print(audit())
