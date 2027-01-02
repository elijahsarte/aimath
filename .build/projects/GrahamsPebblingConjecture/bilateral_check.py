"""Exact primal and dual checks for two normalized row relaxations.

Each row is (A,I,J,B). Normalize partner order and threshold to one.
The last column of each matrix multiplies the overhead. Row weights
are nonnegative. All comparisons use integers, including the witnesses.
These are arithmetic obstructions, with no claim of graph realizability.
"""
from itertools import product
from pentagon_rows import optimum


def columns(c):
    A, I, J, B = c
    a, x, y, b = [(z+1)//2 for z in c]
    u, v = I//2, J//2
    F, R = (I+v+1)//2-x, (J+u+1)//2-y
    k = optimum(c)
    m = sum(c)
    assert 2*u+3*v+2*a+2*B <= 3+b+2*F+R+4*k
    assert 2*(u+v+min(A, B)) <= 2+3*k+F+R
    common = (1, -x-y, -x-a, I+y+2*A, x+a+F, y+b+R, k-m, k)
    yield common + (x+y+B, J+2*B+4*x, x)
    yield common + (-y-b, J+2*B+x, m-4*k-min(A, B))


COMMON = (1, -2, -1, 4, 2, 2, -4, 1)
RHS = (COMMON + (3, 7, 1), COMMON + (-1, 4, 3))
BASE = (0, 1, 1, 0, 0, 0, 1, 0)
OVERHEAD = (BASE + (0, 0, 0), BASE + (1, 0, 0))
DUAL = ((3, 0, 4, 2, 2, 1, 4, 0, 0, 1, 0),
        (2, 0, 6, 7, 1, 1, 11, 0, 6, 7, 2))
WITNESSES = (
    (20, 10, {(1, 0, 2, 0): 4, (1, 1, 0, 1): 4, (0, 1, 2, 0): 2,
              (0, 1, 3, 0): 5, (1, 0, 12, 1): 2, (1, 3, 3, 0): 3}),
    (69, 36, {(0, 5, 2, 0): 9, (1, 0, 0, 1): 14, (0, 2, 1, 0): 12,
              (0, 1, 2, 0): 3, (0, 7, 1, 0): 6, (0, 1, 11, 0): 6,
              (0, 2, 2, 0): 18, (1, 0, 12, 1): 1}),
)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def verify():
    for i, (p, d, rows) in enumerate(WITNESSES):
        assert sum(rows.values()) == p
        lhs = [d*x for x in OVERHEAD[i]]
        for row, copies in rows.items():
            col = tuple(columns(row))[i]
            lhs = [x+copies*y for x, y in zip(lhs, col, strict=True)]
        assert all(x <= p*y for x, y in zip(lhs, RHS[i], strict=True))
        assert min(DUAL[i]) >= 0
        price = dot(DUAL[i], OVERHEAD[i])
        assert price > 0 and price*d == dot(DUAL[i], RHS[i])*p
    count = 0
    for c in product(range(6), range(20), range(20), range(6)):
        for dual, col in zip(DUAL, columns(c), strict=True):
            assert dot(dual, col) >= 0, (dual, c)
        count += 1
    assert count == 14400
    print("Checked", count, "rows and exact relaxation witnesses at 1/2 and 12/23")


if __name__ == '__main__':
    verify()
