"""Sharp additive toggle threshold in the range w,b >= 2C >= 4."""

from itertools import product

from toggle_balance import intervals, rows


def minimum_j(c, w, b):
    """Least integer j permitting a nonnegative integral assignment."""
    if c < 2 or min(w, b) < 2*c:
        raise ValueError("requires C >= 2 and both blocks of size >= 2C")
    general = (c-1)*(w+b) - 4*c + 2
    shore = (c+1)*b - 2*c + c*c - max(0, 3*c-w)
    return (max(general, shore) + 1) // 2


def check(c, w, b):
    j = minimum_j(c, w, b)
    inside, outside = ([c]*(2*c) + [c+1]*(n-2*c) for n in (w, b))
    for a, d, lower, upper in rows(j, c, w, b):
        low = sum(inside[:a]) + sum(outside[:d])
        high = sum(inside[w-a:]) + sum(outside[b-d:])
        assert lower <= low <= high <= upper, (c, w, b, a, d)
    assert next(intervals(j-1, c, w, b), None) is None, (c, w, b)
    assert any(i == sum(inside) and lo <= sum(outside) <= hi
               for i, lo, hi in intervals(j, c, w, b)), (c, w, b)


if __name__ == "__main__":
    cases = 0
    for c in range(2, 9):
        for w, b in product(range(2*c, 4*c+5), range(2*c, 3*c+2)):
            check(c, w, b)
            cases += 1
    print(f"Verified witnesses and both threshold sides in {cases} cases.")
