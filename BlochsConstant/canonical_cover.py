"""Check the geometric partition of VariableRadius47 at 3be1735."""
from fractions import Fraction as Q
from itertools import pairwise, product

DATA = """
0 1/250 0 99999/100000
0 17/40 99999/100000 1
1/250 33/4000 0 7/10
1/250 1/40 7/10 9/10
1/250 2/5 9/10 99999/100000
33/4000 11/40 0 1/2
33/4000 3/10 1/2 7/10
1/40 3/10 7/10 4/5
1/40 9/20 4/5 9/10
11/40 3/10 1/4 1/2
11/40 5/16 3/20 1/4
11/40 7/20 1/10 3/20
11/40 3/5 0 1/10
3/10 2/5 11/20 7/10
3/10 17/40 17/40 1/2
3/10 17/40 7/10 3/4
3/10 9/20 3/4 4/5
3/10 37/80 1/2 21/40
3/10 19/40 21/40 11/20
3/10 1/2 2/5 17/40
3/10 21/40 1/4 2/5
5/16 7/20 3/20 7/40
5/16 57/160 7/40 9/40
5/16 29/80 9/40 1/4
7/20 113/320 1/8 13/80
7/20 57/160 13/80 7/40
7/20 23/64 9/80 1/8
7/20 29/80 1/10 9/80
113/320 23/64 1/8 3/20
113/320 29/80 3/20 13/80
57/160 29/80 13/80 9/40
23/64 29/80 9/80 3/20
29/80 3/8 3/20 1/4
29/80 11/20 1/8 3/20
29/80 23/40 1/10 1/8
3/8 43/80 1/5 1/4
3/8 11/20 3/20 1/5
2/5 133/320 197499/200000 99999/100000
2/5 67/160 39/40 197499/200000
2/5 17/40 3/5 7/10
2/5 17/40 9/10 39/40
2/5 19/40 11/20 3/5
17/40 9/20 13/20 3/4
17/40 19/40 3/5 13/20
17/40 39/80 9/20 1/2
17/40 1/2 17/40 9/20
9/20 19/40 13/20 7/10
37/80 77/160 1/2 41/80
37/80 39/80 41/80 21/40
"""


def canonical(t, v):
    return (3-t*t)*t*t*v <= 1-3*t*t


def verify():
    cells = [tuple(map(Q, line.split())) for line in DATA.strip().splitlines()]
    ts = sorted({Q(0), Q(3, 5)} | {x for row in cells for x in row[:2]})
    vs = sorted({Q(0), Q(1)} | {x for row in cells for x in row[2:]})
    covered = excluded = 0
    for (l, r), (s, t) in product(pairwise(ts), pairwise(vs)):
        if not canonical(l, s):
            excluded += 1
            continue
        assert any(a <= l <= r <= b and c <= s <= t <= d
                   for a, b, c, d in cells), (l, r, s, t)
        covered += 1
    return len(cells), covered, excluded


if __name__ == "__main__":
    print(verify())
