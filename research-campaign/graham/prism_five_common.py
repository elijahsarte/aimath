"""OpenAI Codex. Ordered blockers, source reserves and paired prefixes."""
from collections import Counter
from itertools import product
from prism_shared_mix import follow, move, transfer


def reachable(arcs, exit, forbidden):
    sites = {'x'}
    for _ in range(4):
        sites.update(w for v, w in arcs if v in sites and w not in forbidden)
    return exit in sites


def check_suffix(stats):
    # Retain only x, J, H, Y and the exits, compressing transit chains.
    fixed = {('x', 'J'), ('J', 'H'), ('H', 'a')}
    optional = sorted({(v, w) for v in 'xJHY' for w in 'JHYad'
                       if v != w} - fixed)
    assert len(optional) == 14
    for mask in range(1 << len(optional)):
        arcs = fixed | {e for i, e in enumerate(optional) if mask >> i & 1}
        if (reachable(arcs, 'a', 'JY') or reachable(arcs, 'a', 'HY')
                or reachable(arcs, 'd', 'Y')):
            stats['exclusions'] += 1
        elif reachable(arcs, 'd', 'J'):
            assert reachable(arcs, 'd', 'JH')
            # No selected path avoiding J can encounter H even if
            # a different path avoids both blockers.
            assert not (reachable(arcs, 'H', 'J') and
                        reachable(arcs | {('x', 'H')}, 'd', 'JY'))
            assert not reachable(arcs, 'H', 'JY')
            stats['clean suffix'] += 1
        else:
            stats['no replay path'] += 1


def check_reserves(stats):
    for m in range(1, 7):
        tokens = 'E'*m + 'x'*(6-m)
        reserve = 'E'*min(m, 2)
        if m < 6:
            reserve += 'x'
        left = list(tokens)
        for site in reserve:
            left.remove(site)
        if len(reserve) < 3:
            reserve += left.pop()
        assert len(left) == len(reserve) == 3
        for start in set(left):
            for order in (['Y', 'EY', 'YE'] if start == 'x' else ['Y']):
                D = Counter(reserve*2)
                D['d'] = 2
                T = Counter(x=1, Y=1)
                transfer(D, T, 'd')
                transfer(D, T, start)
                if start == 'E' or 'E' in order:
                    transfer(D, T, 'E')
                follow(T, start + order + 'dr')
                assert T['r'] == 1
                stats['reserve paths'] += 1


def check_clean(stats):
    for u in 'ab':
        for hole in ['H', 'J', None]:
            D = Counter(x=12, H=1, J=1)
            T = Counter({v: 1 for v in 'xHJ' if v != hole})
            transfer(D, T, 'x')
            if hole is not None:
                follow(D, 'xHJ'[:'xHJ'.index(hole)+1])
                transfer(D, T, hole)
            follow(T, 'xHJ' + u)
            for _ in range(4):
                move(D, 'x', 'Z')
            for _ in range(2):
                move(D, 'Z', u)
            transfer(D, T, u)
            move(T, u, 'r')
            assert T['r'] == 1
            stats['duplicate prefixes'] += 1
    for u, v in product('ab', repeat=2):
        D = Counter((u, v))
        D['Z'] = 4
        for w in (u, v):
            move(D, 'Z', w)
        for w in 'ab':
            while D[w] >= 2:
                move(D, w, 'r')
        assert D['r'] == 2
        stats['assignments'] += 1


if __name__ == '__main__':
    assert __debug__
    counts = Counter()
    check_suffix(counts)
    check_reserves(counts)
    check_clean(counts)
    print(counts)
