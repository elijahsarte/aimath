"""Exact onset of endpoint-optimal two-choice menus on the stable frontier."""
from itertools import product

from menu_checks import minimum_menu
from menu_limit_checks import menu_limits
from ray_checks import compile_rays, stabilization


def two_choice_tail(groups, p, loss):
    """Return least stable budget attaining a nonnegative endpoint cap,
    the cap there, and the two witnessing fastest intercepts (possibly equal).
    Return None for a stationary frontier that never qualifies.
    """
    if min(p, loss) < 0:
        raise ValueError("negative demand")
    start, d, _ = stabilization(groups)
    points = groups[d]
    e = min(max(x for x, _ in points) - p, max(y for _, y in points) - loss)
    left = max((x, y) for x, y in points if y >= loss + e)
    right = max(((x, y) for x, y in points if x >= p + e), key=lambda z: z[1])
    u, v = left[0] - p, right[1] - loss
    need = max(0, -e, -u, -v, e - u - v - 1)
    if not d:
        return None if need else (start, e, left, right)
    k = max(start, (need + d - 1) // d)
    return k, e + d*k, left, right


def check():
    donors = [((), 1), ((6,), 1), ((2, 15), 2), ((8, 30), 1)]
    cases = delayed = 0
    for size in range(1, 4):
        for ds in product(donors, repeat=size):
            groups = compile_rays(ds)
            start, d, _ = stabilization(groups)
            for p, loss in product((0, 7, 32), (0, 14, 49)):
                k, cap, a, b = two_choice_tail(groups, p, loss)
                for j in range(start, k + 3):
                    n = cap + (j-k)*d
                    args = groups, j, p, loss
                    rows = dict(menu_limits(*args))
                    limit = rows[min(2, max(rows))]
                    assert (n >= 0 and limit == n+1) == (j >= k)
                    if j >= k:
                        assert max(rows.values()) == n+1
                        assert len(minimum_menu(*args, n)[0]) <= 2
                        assert minimum_menu(*args, n+1) is None
                        for i in range(n+1):
                            assert any(p+i <= x+d*j and loss+n-i <= y+d*j
                                       for x, y in (a, b))
                    elif n >= 0 and max(rows.values()) == n+1:
                        delayed += 1
                    cases += 1
    # The endpoint bound can be attainable strictly before two choices suffice.
    groups = compile_rays([((5,), 1)] * 8)
    assert list(menu_limits(groups, 2, 0, 28)) == [(0, 0), (1, 25), (2, 32), (3, 33)]
    assert two_choice_tail(groups, 0, 28) == (3, 36, (10, 53), (24, 32))
    assert len(minimum_menu(groups, 3, 0, 28, 36)[0]) == 2
    huge = 10**100
    assert two_choice_tail(groups, 4*huge+24, 0)[:2] == (huge, 0)
    assert two_choice_tail(compile_rays([]), 1, 0) is None
    assert two_choice_tail(compile_rays([]), 0, 0)[:2] == (0, 0)
    print(f"{cases} grid cases ({delayed} delayed), strict gap and huge budget passed")


if __name__ == "__main__":
    check()
