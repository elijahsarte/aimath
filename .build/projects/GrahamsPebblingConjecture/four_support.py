"""Verify the four-occupied-vertex pentagon threshold by exact move recursion."""
from itertools import combinations
from math import comb

from pentagon_rows import optimum


def verify():
    for demand in range(2, 10):
        mass = 4*demand - 1
        count = 0
        for cuts in combinations(range(1, mass+5), 4):
            points = (0, *cuts, mass+5)
            row = tuple(b-a-1 for a, b in zip(points, points[1:]))
            if row.count(0) > 1:
                continue
            if row[0] + optimum(row[1:]) < demand:
                raise AssertionError((demand, row))
            count += 1
        expected = 5*comb(mass-1, 3) + comb(mass-1, 4)
        witness = (1, 4*demand-5, 1, 1)
        if count != expected or sum(witness) != mass-1 or optimum(witness) != demand-1:
            raise AssertionError((demand, count, expected, witness))
        print(demand, count, witness)


if __name__ == "__main__":
    verify()
