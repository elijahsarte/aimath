"""OpenAI Codex. Extra holes represented by a tuple of destination IDs per row."""
from itertools import combinations, product


def possible(rows, j, h):
    m = j-h
    if sum(len(t) for _, _, t in rows) != h+2*m:
        return False
    tips = sorted({x for _, _, t in rows for x in t})
    quota = tuple(max(0, sum(t.count(x) for _, _, t in rows)-m) for x in tips)
    if sum(quota) > h:
        return False
    states = {(0, 0, 0, quota)}
    for u, v, t in rows:
        nxt = set()
        for a, b in product(range(u+1), range(v+1)):
            lo = len(t) if (u, v) != (a, b) else max(0, len(t)-m)
            for c in range(lo, min(len(t), h-a-b)+1):
                for frozen in combinations(t, c):
                    for x, y, z, need in states:
                        if max(x+a, y+b, z+c) <= h:
                            residual = tuple(max(0, n-frozen.count(k))
                                             for k, n in zip(tips, need))
                            nxt.add((x+a, y+b, z+c, residual))
        states = nxt
    return (h, h, h, (0,)*len(tips)) in states


def explicit(rows, j, h):
    edges = [(i, x) for i, (_, _, t) in enumerate(rows) for x in t]
    def ports(i, used, blocked):
        if i == len(rows):
            return all(s == 3 for s in used)
        u, v, _ = rows[i]
        for mask in product((0, 1, 2), repeat=h):
            a, b = mask.count(1), mask.count(2)
            if a > u or b > v or ((a, b) != (u, v) and i in blocked):
                continue
            if any((s & k) or (k and (i, l) in blocked)
                   for l, (s, k) in enumerate(zip(used, mask))):
                continue
            if ports(i+1, tuple(s|k for s, k in zip(used, mask)), blocked):
                return True
        return False
    for labels in product(range(j), repeat=len(edges)):
        if any(labels.count(l) != 1+(l >= h) for l in range(j)):
            continue
        if any(len({e[k] for e, c in zip(edges, labels) if c == l}) != 2
               for l in range(h, j) for k in (0, 1)):
            continue
        if ports(0, (0,)*h, {i if c >= h else (i, c)
                              for (i, _), c in zip(edges, labels)}):
            return True
    return False


if __name__ == '__main__':
    from incidence import feasible
    count = strict = 0
    for j, h in [(2, 1), (3, 1), (3, 2)]:
        for edges in combinations(product(range(3), range(3)), 2*j-h):
            for bits in product(range(2), repeat=6):
                rows = [(bits[2*i], bits[2*i+1], tuple(x for r, x in edges if r == i))
                        for i in range(3)]
                plain = feasible([(u, v, len(t)) for u, v, t in rows], j, h)
                ans = possible(rows, j, h)
                assert not ans or plain
                if plain:
                    assert explicit(rows, j, h) == ans
                    strict += not ans
                count += 1
    print(count, strict)
