"""Integer checks for the third- and quarter-price relaxations."""
from itertools import product
from bilateral_check import columns, RHS, OVERHEAD, dot
from pentagon_rows import optimum


CASES = (
    (3, 625, 325, (0, 0, 6, 8, 1, 1, 13, 0, 6, 8, 1),
     {(0, 1, 2, 0): 66, (0, 6, 0, 1): 39, (0, 2, 1, 0): 196,
      (1, 1, 0, 1): 91, (0, 7, 1, 0): 25, (0, 1, 11, 0): 38,
      (0, 2, 2, 0): 143, (0, 8, 12, 0): 27}),
    (4, 455, 234, (0, 0, 9, 11, 1, 1, 17, 0, 9, 11, 1),
     {(0, 1, 2, 0): 1, (0, 0, 0, 1): 97, (0, 2, 1, 0): 86,
      (1, 1, 1, 1): 1, (0, 7, 1, 0): 110, (0, 1, 11, 0): 37,
      (0, 2, 2, 0): 111, (1, 0, 10, 0): 12}),
)


def price(row, scale):
    A, I, J, B = row
    if A == B == 1:
        if scale == 3:
            m = sum(row)
            return 2 + int(4*((m-1)//4)+3 <= m)
        if I % 4 == J % 4 == 0:
            return 2
        return 4 if I % 4 == J % 4 == 1 else 3
    return int(A+B > 0 or (I % 2 == J % 2 == 1 and I//2 % 2 != J//2 % 2))


def column(row, scale):
    return (*tuple(columns(row))[1][:-1], scale*(sum(row)-4*optimum(row))-price(row, scale))


def verify():
    for scale, p, d, dual, witness in CASES:
        assert sum(witness.values()) == p
        rhs = (*RHS[1][:-1], 3*scale)
        lhs = [x*d for x in OVERHEAD[1]]
        for row, copies in witness.items():
            lhs = [x+copies*y for x, y in zip(lhs, column(row, scale), strict=True)]
        assert all(x <= p*y for x, y in zip(lhs, rhs, strict=True))
        assert min(dual) >= 0 and dot(dual, OVERHEAD[1]) > 0
        assert p*dot(dual, rhs) == d*dot(dual, OVERHEAD[1])
        count = 0
        for c in product(range(4), range(16), range(16), range(4)):
            assert dot(dual, column(c, scale)) >= 0
            A, I, J, B = c
            for i, j in ((1, 0), (0, 1), (1, 1)):
                assert price((A, I+i, J+j, B), scale) <= price(c, scale)+i+j
            count += 1
        assert count == 4096
        print("Checked", count, "prices with denominator", scale, "and witness", d, p)


if __name__ == '__main__':
    verify()
