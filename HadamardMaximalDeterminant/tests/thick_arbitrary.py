"""Body-only certificate for arbitrary simple graphs within thick feet."""
from fractions import Fraction as F
from itertools import product

TARGET = 662671875**2


def bound(n, k):
    m, length = 23-n, 20+3*n
    weights = range(6, 7+n-k)
    shifts = [F(w*(length-3*w), 5*length) for w in weights]
    d = 6-min(shifts)
    base = 5**(n-1)*length*d**m
    if k == 3 and n <= 5:
        inside = min(min(r, 1-r) for r in shifts)
        across = min(1-F(3*w*v, 5*length)
                     for w, v in product(weights, repeat=2)
                     if w+v <= n+9)
        q, r = divmod(m, k)
        same = k*q*(q-1)+2*r*q
        assert inside >= across > 0
        norm2 = (same*inside**2+(m*(m-1)-same)*across**2)/d**2
        t = F(1) if n < 5 else F(3, 4)
        assert norm2 >= t*t
        base /= 1+t*t/(2+4*t/3)
    return base


if __name__ == "__main__":
    rows = [(bound(n, k), n, k) for k in range(3, 12)
            for n in range(k, 24-k)]
    value, n, k = max(rows)
    assert value < TARGET
    print(len(rows), "cases, largest upper bound", int(value), "at", n, k)
