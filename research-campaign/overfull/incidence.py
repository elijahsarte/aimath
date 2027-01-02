"""Frozen and mobile hole projection. Rows are u-edge, v-edge, extra holes."""
from itertools import product, combinations, combinations_with_replacement


def feasible(rows, j, h):
    states = {(0, 0, 0)}
    for u, v, d in rows:
        opts = [(a, b, c) for a in range(u+1) for b in range(v+1)
                for c in range(max(0, d-j+h), min(d, h-a-b)+1)
                if c == d or (a, b) == (u, v)]
        states = {tuple(map(sum, zip(p, q))) for p in states for q in opts}
        states = {p for p in states if max(p) <= h}
    return (h, h, h) in states and sum(d for _, _, d in rows) == 2*j-h


def brute(rows, j, h):
    # Explicit colors with U,V,R frozen slots and two indistinct mobile slots.
    def visit(i, used, mobile):
        if i == len(rows):
            return all(x == 7 for x in used) and all(x == 2 for x in mobile)
        u, v, d = rows[i]
        for masks in product((0, 1, 2, 4), repeat=h):
            if any(x & y for x, y in zip(used, masks)):
                continue
            a, b, c = map(masks.count, (1, 2, 4))
            if a > u or b > v or c > d or (c < d and (a, b) != (u, v)):
                continue
            for subset in combinations(range(j-h), d-c):
                if any(mobile[k] == 2 for k in subset):
                    continue
                if visit(i+1, tuple(x|y for x, y in zip(used, masks)),
                         tuple(x+(k in subset) for k, x in enumerate(mobile))):
                    return True
        return False
    return visit(0, (0,)*h, (0,)*(j-h))


if __name__ == '__main__':
    count = passed = 0
    for j, h in [(1, 0), (2, 1), (3, 2)]:
        types = product(range(2), range(2), range(j+1))
        for rows in combinations_with_replacement(types, 4):
            if sum(d for _, _, d in rows) != 2*j-h:
                continue
            answer = feasible(rows, j, h)
            assert answer == brute(rows, j, h), rows
            count += 1
            passed += answer
    print(count, passed)
