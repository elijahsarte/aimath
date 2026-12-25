"""Rotation counts and independent full-matrix witnesses for cycle substitutions."""
from math import comb, gcd

from ctypes import Structure
from paths import I, scan
from overlap import determinant
from cographs import certify


class Result(Structure):
    _fields_ = [(key, I) for key in ('seen', 'bad', 'best', 'd', 'e')] + [('word', I*23)]


def necklaces(n, length):
    total = 0
    for rotation in range(length):
        blocks = gcd(rotation, length)
        size, rem = divmod(n, length//blocks)
        if not rem:
            total += comb(size+blocks-1, size-blocks)
    assert total % length == 0
    return total//length


def direct(parts):
    labels = [(i, j) for i, part in enumerate(parts)
              for j, size in enumerate(part) for _ in range(size)]
    matrix = [[6 if x == y else int(l == r or (l[0]-r[0]) % len(parts) in (1, len(parts)-1))
               for y, r in enumerate(labels)] for x, l in enumerate(labels)]
    return (determinant(matrix),
            -determinant([row+[1] for row in matrix]+[[1]*len(labels)+[0]]))


def verify(rows, results):
    print('length necklaces infeasible maximum witness (order 23)')
    for n in range(6, 24):
        chain = [(a, b) for a, b, part in rows if sum(part) == n]
        for length in range(6, n+1):
            r = results[n][length]
            assert r.seen == necklaces(n, length) > r.bad >= 0
            parts = tuple(rows[j][2] for j in r.word[:length])
            assert sum(map(sum, parts)) == n
            assert direct(parts) == (r.d, r.e)
            assert 4*r.d-r.e == r.best > 0
            certify(chain, r.d, r.e)
            if n == 23:
                print(length, r.seen, r.bad, r.best, parts)


if __name__ == '__main__':
    verify(*scan('rings', Result))
