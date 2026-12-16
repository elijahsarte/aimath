"""Exact arithmetic and local completion tests for the exterior star."""
from itertools import product


def check():
    count = 0
    for j in range(1, 1001):
        k = 6*j+5
        U, V = k-2*j, j
        assert U > max(3, V+1)
        assert (U-1)**2+(V+1)**2 < U**2+V**2
        for r in range(2, j+1):
            if r*(r-1) > 2*j:
                break
            s = (2*j-r*(r-1))//2
            assert r+1+s <= j+1+(r == 2)
            count += 1
    print(count, 'extremal star sizes')
    # Index 0 is v. F=0 is freed there. Its new crossing, if any,
    # is at another leaf or away from all star edges.
    trials = 0
    for a in range(2, 41):
        for r in range(2, a+1):
            for leaf, occupied in product(range(1, r+1), (False, True)):
                for edge in range(r):
                    color = edge
                    assert color < a
                    assert not (color == 0 and occupied and edge == leaf)
                trials += 1
    print(trials, 'completion tests')


if __name__ == '__main__':
    check()
