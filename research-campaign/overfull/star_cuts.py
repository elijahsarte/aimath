"""OpenAI Codex. Simultaneous one-toggle cut constraints for a fixed frozen assignment."""
from itertools import combinations, product
from collections import Counter


def possible(edges, inside, allowed, center=None):
    # allowed[v] is the set of split counts allowed after toggling row v.
    sides = [[e for e in edges if (e[0] in inside) == side] for side in (False, True)]
    for s in range(min(map(len, sides))+1):
        if center is not None and s not in center:
            continue
        if any((len(side)-s) % 2 for side in sides):
            continue
        def choices(side, bit):
            rows = Counter(i for i, _ in side)
            tips = Counter(j for _, j in side)
            q = (len(side)-s)//2
            for chosen in combinations(side, s):
                x = Counter(i for i, _ in chosen)
                y = Counter(j for _, j in chosen)
                if any(rows[i]-x[i] > q for i in rows):
                    continue
                if any(tips[j]-y[j] > q for j in tips):
                    continue
                if all(s+rows[i]-2*x[i] in ok for i, ok in allowed.items()
                       if (i in inside) == bit):
                    yield y
        right = list(choices(sides[1], True))
        for a in choices(sides[0], False):
            if any(max((a+b).values(), default=0) <= s for b in right):
                return True
    return False


def explicit(edges, inside, allowed, center=None, pairs=()):
    if not edges:
        def split(side):
            return sum((a in side) != (b in side) for a, b in pairs)
        return ((center is None or split(inside) in center)
                and all(split(inside ^ {i}) in ok for i, ok in allowed.items()))
    (i, j), *rest = edges
    return any(explicit(rest[:k]+rest[k+1:], inside, allowed, center, pairs+((i, r),))
               for k, (r, t) in enumerate(rest) if i != r and j != t)


if __name__ == '__main__':
    from random import Random
    from toggle_flow import solve
    rng = Random(27)
    count = passed = 0
    for m in range(1, 6):
        for _ in range(800):
            edges = rng.choices(list(product(range(6), range(5))), k=2*m)
            inside = set(range(rng.randrange(1, 6)))
            def subset():
                return {i for i in range(m+1) if rng.randrange(5)}
            allowed = {i: subset() for i in range(6)}
            center = subset()
            ans = possible(edges, inside, allowed, center)
            assert ans == explicit(edges, inside, allowed, center)
            assert ans == solve(edges, inside, allowed, center)
            count += 1
            passed += ans
    print(count, passed)
