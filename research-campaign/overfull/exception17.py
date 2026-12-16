"""Exact arithmetic checks for the (k,j,s)=(17,2,16) shore case."""


def graphical(degrees):
    d = sorted(degrees, reverse=True)
    if sum(d) % 2:
        return False
    for q in range(1, len(d) + 1):
        lhs = sum(d[:q])
        rhs = q * (q - 1) + sum(min(q, x) for x in d[q:])
        if lhs > rhs:
            return False
    return True


def replay():
    # Equality in the shore estimate forces an interior K_16, 11
    # crossing edges, and zero deficiency on the opposite shore R.
    # Thus sum_v(17-deg_R(v))=11. The first odd size not excluded
    # by simplicity is 19; realize it with deficits (11,0,...,0).
    for r in range(1, 18):
        assert r * (18 - r) >= 17 > 11
    r = 19
    deficits = [11] + [0] * (r - 1)
    degrees = [17 - x for x in deficits]
    assert sum(deficits) == 11
    assert max(degrees) <= r - 1
    assert graphical(degrees)
    assert sum(degrees) == 17 * r - 11
    print("odd r<19 excluded; r=19 degree sequence graphical:",
          sorted(degrees), "sum", sum(degrees))


if __name__ == "__main__":
    replay()
