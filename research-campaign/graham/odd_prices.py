"""OpenAI Codex. Check the sharp support-price inequality on odd cycles."""
from functools import lru_cache
from prism_prices import compositions


def threshold(d):
    return (4*(1<<d)-2)//3+1


def witness(d):
    D = 1 << d
    z, r = divmod(D,3)
    # Positions d and d+1 are the adjacent far ends.
    c = [0]*(2*d+1)
    if r == 1:
        c[d:d+2] = [2*z+1,2*z]
    else:
        c[d-1:d+2] = [1,2*z-1,2*z+2]
    return tuple(c)


def directions(c):
    d = len(c)//2
    D = 1 << d
    for a in (c[1:],c[:0:-1]):
        w = sum(x << (d-1-i) for i,x in enumerate(a[:d]))
        out = sum(x << i for i,x in enumerate(reversed(a[d:])))
        if w + out//D >= D:
            yield w


def audit(d,limit):
    n = 2*d+1
    p = threshold(d)
    @lru_cache(None)
    def price(c):
        if c[0]:
            return 1
        best = limit+1
        for i,v in enumerate(c):
            if v >= 2:
                for j in ((i-1)%n,(i+1)%n):
                    z = list(c)
                    z[i] -= 2
                    z[j] += 1
                    best = min(best,1+price(tuple(z)))
        return best
    total = solved = tight = 0
    for mass in range(limit+1):
        for raw in compositions(n-1,mass):
            c = (0,)+raw
            total += 1
            m = price(c)
            assert (m <= mass) == bool(list(directions(c))), (c,m)
            if m <= mass:
                solved += 1
                value = m + sum(bool(x) for x in c)
                assert value <= p+2
                tight += value == p+2
    print(n,limit,total,solved,tight,flush=True)


if __name__ == '__main__':
    for d in range(2,101):
        c = witness(d)
        assert sum(c)+sum(bool(x) for x in c) == threshold(d)+2
        assert len(list(directions(c))) == 1
        for i,x in enumerate(c):
            if x:
                assert not list(directions(c[:i]+(x-1,)+c[i+1:]))
    for d,limit in ((2,10),(3,12),(4,9)):
        audit(d,limit)
