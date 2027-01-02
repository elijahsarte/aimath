"""Exact rank-two test for thick spiders with unequal clique bodies."""
from itertools import combinations_with_replacement

from thick_schur import eliminate, predict, profile


def rank_two(legs, p):
    """Each leg is (body size, foot determinant, foot numerator)."""
    h = {1: 1, 4: 3}[p]
    n = sum(b for b, _, _ in legs)
    length = 5*p+h*n
    d, a, m, w2, e = 1, 0, 0, 0, 0
    bad = []
    for b, c, f in legs:
        u, w = 5*c-b*f, 5+b
        if u <= 0:
            bad.append(u)
        e = u*e+f*(w2-2*w*m+w*w*a)
        w2 = u*w2+f*w*w*d
        m = u*m+f*w*d
        a = u*a+f*d
        d *= u
        assert d*e == a*w2-m*m
    plus = length*d+h*w2
    score = plus-5*(length*a+h*e)
    assert d*score == (d-5*a)*plus+5*h*m*m
    value, rem = divmod(5**(n-len(legs))*score, 5)
    assert not rem
    return (value, len(bad) <= 1 and plus > 0 and score > 0), bad


def full_matrix(legs, p):
    # Label vertices by leg and local index, with -1 for a body vertex.
    vertices = [(i, j) for i, (b, foot) in enumerate(legs)
                for j in [-1]*b+list(range(len(foot)))]

    def entry(i, j, s, t):
        if j == t == -1:
            return 1
        if min(j, t) == -1:
            return int(i != s)
        return legs[i][1][j][t] if i == s else 0

    matrix = [[p*(6 if r == q else entry(*x, *y))-int(p == 4)
               for q, y in enumerate(vertices)] for r, x in enumerate(vertices)]
    det, pd = eliminate(matrix)
    value, rem = divmod(det, p**(len(vertices)-1))
    assert not rem
    return value, pd


def verify():
    def foot(n, clique=False):
        return [[6 if i == j else int(clique) for j in range(n)] for i in range(n)]

    types = [(1, foot(1)), (2, foot(3, True)), (3, foot(2)),
             (5, foot(6)), (6, foot(5)), (7, foot(5)), (8, foot(4)),
             (10, foot(4)), (11, foot(3, True))]
    profiles = [(b, *profile(matrix)) for b, matrix in types]
    counts = [0]*5
    for ids in combinations_with_replacement(range(len(types)), 3):
        legs = [profiles[i] for i in ids]
        for p in (1, 4):
            result, bad = rank_two(legs, p)
            assert result == full_matrix([types[i] for i in ids], p), (ids, p)
            assert result == rank_two(legs[::-1], p)[0]
            value, pd = result
            counts[0] += 1
            counts[1] += value == 0
            counts[2] += value > 0 and not pd
            counts[3] += pd and bad == [0]
            counts[4] += pd and len(bad) == 1 and bad[0] < 0
    for b in range(1, 9):
        for k in range(3, 9):
            for p in (1, 4):
                h = 1 if p == 1 else 3
                if 5*(5*p+b*h*k) >= h*(5+b)**2:
                    feet = [(c, f) for _, c, f in profiles[:k]]
                    assert rank_two([(b, c, f) for c, f in feet], p)[0] == predict(b, feet, p)
    print('total, singular, positive indefinite, PD with zero, PD with negative', counts)
    assert all(counts)


if __name__ == '__main__':
    verify()
