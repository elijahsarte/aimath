"""Exact thick-spider Schur test for equal clique bodies and arbitrary PD feet."""
from itertools import combinations_with_replacement


def eliminate(matrix):
    """Return determinant and Sylvester test, pivoting past zero minors."""
    sign = prev = 1
    positive = True
    while len(matrix) > 1:
        if not matrix[0][0]:
            positive = False
            i = next((i for i, row in enumerate(matrix) if row[0]), None)
            if i is None:
                return 0, False
            matrix[i], matrix[0] = matrix[0], matrix[i]
            sign *= -1
        pivot = matrix[0][0]
        positive &= pivot > 0
        matrix = [[(pivot*x-row[0]*y)//prev for x, y in zip(row[1:], matrix[0][1:])]
                  for row in matrix[1:]]
        prev = pivot
    det = sign*matrix[0][0]
    return det, positive and det > 0


def profile(foot):
    c, pd = eliminate(foot.copy())
    assert pd
    return c, c-eliminate([[x-1 for x in row] for row in foot])[0]


def predict(b, profiles, p):
    """Return p det(B - (1-H/p)J) and positivity for C >= 0."""
    k = len(profiles)
    h = p-1 if p == 4 else 1
    length = 5*p+b*h*k
    cost = 5*length-h*(5+b)**2
    assert p in (1, 4) and cost >= 0
    d, t, positive = 1, 0, True
    for c, f in profiles:
        u = 5*c-b*f
        positive &= u > 0
        d, t = d*u, t*u+d*f
    margin = length*d-cost*t
    value, rem = divmod(5**((b-1)*k)*margin, 5)
    assert not rem
    return value, positive and margin > 0


def direct(b, feet, p):
    n = len(feet)*b
    size = n+sum(map(len, feet))
    matrix = [[0]*size for _ in range(size)]
    for i in range(n):
        for j in range(n):
            matrix[i][j] = 6 if i == j else 1
    start = n
    for leg, foot in enumerate(feet):
        for i, row in enumerate(foot, start):
            matrix[i][start:start+len(row)] = row
            for j in range(n):
                matrix[i][j] = matrix[j][i] = int(j//b != leg)
        start += len(foot)
    det, pd = eliminate([[p*x-int(p == 4) for x in row] for row in matrix])
    value, rem = divmod(det, p**(size-1))
    assert not rem
    return value, pd


def verify():
    def graph(n, edge):
        return [[6 if i == j else int(edge(i, j)) for j in range(n)] for i in range(n)]

    feet = [graph(1, None), graph(2, lambda i, j: True),
            graph(3, lambda i, j: abs(i-j) == 1), graph(6, lambda i, j: False)]
    profiles = list(map(profile, feet))
    counts = [0, 0, 0]
    for b, k in ((1, 3), (1, 7), (2, 4), (3, 3), (5, 4)):
        for ids in combinations_with_replacement(range(len(feet)), k):
            for p in (1, 4):
                value, pd = predict(b, [profiles[i] for i in ids], p)
                assert (value, pd) == direct(b, [feet[i] for i in ids], p)
                counts[0] += 1
                counts[1] += value == 0
                counts[2] += value > 0 and not pd
    large = graph(11, lambda i, j: False)
    sample = [large, large, feet[0]]
    result = predict(3, list(map(profile, sample)), 1)
    assert result == direct(3, sample, 1)
    assert result[0] > 0 and not result[1]
    counts[0] += 1
    counts[2] += 1
    assert all(counts)
    print('tests, singular, positive determinant but indefinite', counts)


if __name__ == '__main__':
    verify()
