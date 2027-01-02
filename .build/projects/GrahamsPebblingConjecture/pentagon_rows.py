"""Exact row optima on a pentagon and independent tests of the capacity bounds."""
from functools import cache
from itertools import product


@cache
def optimum(c):
    # The target absorbs arrivals. Any move back out of it can be
    # omitted with its descendants when maximizing target stock.
    best = 0
    for x, count in enumerate(c):
        if count < 2:
            continue
        for y in (x-1, x+1):
            nxt = list(c)
            nxt[x] -= 2
            hit = int(y < 0 or y == 4)
            if not hit:
                nxt[y] += 1
            best = max(best, hit + optimum(tuple(nxt)))
    return best


def arms(a, i, j, b):
    return (a+i//2)//2 + (b+j//2)//2


def routes(a, i, j, b):
    yield arms(a, i, j, b)
    if i >= 2:
        yield arms(a, i-2, j+1, b)
    if j >= 2:
        yield arms(a, i+1, j-2, b)


def check_rows():
    equality = [0]*3
    for c in product(range(10), repeat=4):
        a, i, j, b = c
        best = optimum(c)
        routed = max(routes(*c))
        if best != routed:
            raise AssertionError((c, best, routed))
        gaps = (4*routed+4-sum(c), 2*routed+2-a-(i+1)//2-j//2,
                2*routed+2-b-(j+1)//2-i//2)
        if min(gaps) < 0:
            raise AssertionError((c, gaps))
        for k, gap in enumerate(gaps):
            equality[k] += int(gap == 0)
    if equality != [21, 340, 340]:
        raise AssertionError(equality)
    print('Checked 10000 rows. Equality counts', equality)


if __name__ == '__main__':
    check_rows()
