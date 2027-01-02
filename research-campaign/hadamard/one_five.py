"""OpenAI Codex. Degree-five star with all other row degrees at most three."""

from collections import Counter

from degree_four import states
from degree_three import n
from edge_energy import loss, product, vectors
from one_four import dual, refine, star
from shape_four import solve


def profiles():
    for n3 in range(n):
        for n2 in range(n - n3):
            for n1 in range(1 - n3 % 2, n - n3 - n2, 2):
                yield (n - 1 - n3 - n2 - n1, n1, n2, n3, 0, 1)


def expand(edge_counts=None):
    for profile in profiles():
        if edge_counts is not None and sum(i*t for i,t in enumerate(profile)) // 2 not in edge_counts:
            continue
        for m, h, compressed_rows in states(profile):
            for v in product(*(vectors(t, c, s, (i + m) % 2)
                               for i, (t, (c, s)) in enumerate(zip(profile, compressed_rows)))):
                yield profile, m, h, [(i, x) for i, values in enumerate(v) for x in values]


def initial(edge_counts=None):
    for profile, m, h, rows in expand(edge_counts):
        s, b, q, t = loss(m, rows)
        # Allocate 11/10 at the center and 11 at a leaf of its star.
        if 13 * s >= 2 * b:
            yield profile, m, h, rows, s, q, t


def pure_star(rows):
    assert [d for d, _ in rows].count(1) == 5
    r = [4 * u - 1 for _, u in rows]
    geom = [[24 * (i == j) - 1
             + 4 * ((i == n - 1 and rows[j][0] == 1) or (j == n - 1 and rows[i][0] == 1))
             for j in range(n)] for i in range(n)]
    numerator, denominator = solve(geom, r)
    return sum(a * b for a, b in zip(numerator, r)) == n * denominator


def run():
    first = Counter()
    second = Counter()
    third = Counter()
    for profile, m, h, rows, s, q, t in initial():
        first[m, h] += 1
        if m == 5:
            if pure_star(rows):
                second[m, h] += 1
                if any(dual(m, rows)):
                    third[m, h] += 1
            continue
        for _, residual_inverse, residual_degrees, surplus in star(m, rows, s, q, t):
            if refine(residual_inverse, residual_degrees, surplus):
                second[m, h] += 1
                if any(dual(m, rows)):
                    third[m, h] += 1
    assert list(map(lambda c: sum(c.values()), (first, second, third))) == [687, 361, 237]
    assert all(m == h for m, h in second)
    assert {m for m, _ in third} == {17, 20, 21, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35}
    for stage, counts in enumerate((first, second, third), 1):
        print(stage, sum(counts.values()), sorted(counts.items()), flush=True)


if __name__ == "__main__":
    run()
