"""Sharp additive toggle threshold in the range C >= 2 and w,b >= max(C,4)."""

from itertools import product

from toggle_balance import intervals, rows


def minimum_j(c, w, b):
    """Least integer j permitting a nonnegative integral assignment."""
    if c < 2 or min(w, b) < max(c, 4):
        raise ValueError("requires C >= 2 and both blocks of size >= max(C,4)")
    general = (c-1)*(w+b) - 4*c + 2
    loss = max(0, 3*c-w) if w >= 2*c else max(c, 4*c-2*w)
    shore = (c+1)*b - 2*c + c*c - loss
    return (max(general, shore) + 1) // 2


def balanced(c, n):
    q, r = divmod((c+1)*n - 2*c, n)
    return [q]*(n-r) + [q+1]*r


def check(c, w, b):
    j = minimum_j(c, w, b)
    inside, outside = (balanced(c, n) for n in (w, b))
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
        for w, b in product(range(max(c, 4), 4*c+5), range(max(c, 4), 3*c+2)):
            check(c, w, b)
            cases += 1
    print(f"Verified witnesses and both threshold sides in {cases} cases.")
