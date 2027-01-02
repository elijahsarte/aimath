"""Decode a pooled capacity rate from a single late integer observation."""

from fractions import Fraction

from star_pooling_checks import table


def proven_separator(horizon):
    """A batch that separates every rate with denominator at most horizon."""
    if horizon >= 51:
        return twelfth_sample(horizon - 1)
    if horizon >= 44:
        return eleventh_sample(horizon - 1)
    if horizon >= 38:
        return tenth_sample(horizon - 1)
    if horizon >= 32:
        return ninth_sample(horizon - 1)
    if horizon >= 27:
        return eighth_sample(horizon - 1)
    if horizon >= 22:
        return seventh_sample(horizon - 1)
    if horizon >= 18:
        return sixth_sample(horizon - 1)
    if horizon >= 14:
        return fifth_sample(horizon - 1)
    if horizon >= 11:
        return refined_sample(horizon - 1)
    if horizon >= 8:
        return sharper_sample(horizon - 1)
    if horizon >= 6:
        return sharp_sample(horizon - 1)
    return (horizon - 1)**2 + 1


def decode(score, batch, horizon):
    """Return the unique compatible rate with denominator at most horizon."""
    if score < 0 or horizon < 1 or batch < proven_separator(horizon):
        raise ValueError("need a nonnegative score and a sufficiently late batch")
    for q in range(1, horizon + 1):
        u = (score*q + batch - 1)//batch
        if u*batch//q == score:
            return Fraction(u, q)
    raise ValueError("no compatible rate")


def sample(p):
    """Earlier batch separating all rates with reduced denominator at most p+1."""
    return p*(p-1) + 1


def sharp_sample(p):
    """Improved separator (p-1)^2+1 for denominators at most p+1, p >= 5."""
    return (p - 1)*(p - 1) + 1


def sharper_sample(p):
    """Further separator (p-1)(p-2)+1 for denominators at most p+1, p >= 7."""
    return (p - 1)*(p - 2) + 1


def refined_sample(p):
    """Fourth separator (p-2)^2+1 for denominators at most p+1, p >= 10."""
    return (p - 2)*(p - 2) + 1


def fifth_sample(p):
    """Fifth separator (p-2)(p-3)+1 for denominators at most p+1, p >= 13."""
    return (p - 2)*(p - 3) + 1


def sixth_sample(p):
    """Sixth separator (p-3)^2+1 for denominators at most p+1, p >= 17."""
    return (p - 3)*(p - 3) + 1


def seventh_sample(p):
    """Seventh separator (p-3)(p-4)+1 for denominators at most p+1, p >= 21."""
    return (p - 3)*(p - 4) + 1


def eighth_sample(p):
    """Eighth separator (p-4)^2+1 for denominators at most p+1, p >= 26."""
    return (p - 4)*(p - 4) + 1


def ninth_sample(p):
    """Ninth separator (p-4)(p-5)+1 for denominators at most p+1, p >= 31."""
    return (p - 4)*(p - 5) + 1


def tenth_sample(p):
    """Tenth separator (p-5)^2+1 for denominators at most p+1, p >= 37."""
    return (p - 5)*(p - 5) + 1


def eleventh_sample(p):
    """Eleventh separator (p-5)(p-6)+1 for denominators at most p+1, p >= 43."""
    return (p - 5)*(p - 6) + 1


def twelfth_sample(p):
    """Twelfth separator (p-6)^2+1 for denominators at most p+1, p >= 50."""
    return (p - 6)*(p - 6) + 1


def farey(order):
    """Generate the increasing reduced fractions in [0,1] of denominator <= order."""
    a, b, c, d = 0, 1, 1, order
    out = [(a, b)]
    while c <= order:
        out.append((c, d))
        k = (order + b)//d
        a, b, c, d = c, d, k*c - a, k*d - b
    return out


def check_sample():
    """Verify the earlier sample against every Farey fraction and integer shift."""
    fractions = shifts = improved = 0
    for p in range(3, 121):
        t = sample(p)
        assert t < p*p + 1
        improved += 1
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            shifts += len(vals)
    # The improvement is sharp only from p = 3: p = 2 fails at 1/3 < 1/2.
    assert sample(2) == 3 and 1*3//3 == 1*3//2
    print(f"{fractions:,} Farey samples, {shifts:,} shifted samples, "
          f"{improved} strict improvements over p^2+1")


def check_sharp_sample():
    """Check the sharper separator (p-1)^2+1 and its small boundary cases."""
    fractions = shifts = improved = 0
    for p in range(5, 121):
        t = sharp_sample(p)
        assert t == sample(p) - (p - 1) and t < sample(p)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        fractions += len(base)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The bound starts at p=5; the earlier batch fails at p=4.
    assert sharp_sample(4) == 10
    assert 1*10//5 == 1*10//4 == 2
    # The new separator is the first one at p=5 and p=6.
    for p in (5, 6):
        seq = farey(p + 1)
        for t in range(1, sharp_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    assert 3*16//4 == 4*16//5 == 12
    assert 2*25//5 == 3*25//7 == 10
    for h in range(6, 30):
        t = proven_separator(h)
        try:
            decode(0, t - 1, h)
        except ValueError:
            pass
        else:
            raise AssertionError((h, t - 1))
    print(f"{fractions:,} sharper Farey samples, {shifts:,} shifted samples, "
          f"{improved} strict improvements of (p-1)^2+1 over p(p-1)+1, "
          "plus exact first separators at p=5,6")


def check_sharper_sample():
    """Check (p-1)(p-2)+1 for denominators through p+1 when p >= 7."""
    fractions = shifts = improved = 0
    for p in range(7, 121):
        t = sharper_sample(p)
        assert t == sharp_sample(p) - (p - 1)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The theorem starts at p=7: p=6 fails at 1/6 versus the next fraction.
    assert sharper_sample(6) == 21
    seq = farey(7)
    base = [u*21//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    # The new separator is the first at p=7,8,9.
    for p in (7, 8, 9):
        seq = farey(p + 1)
        for t in range(1, sharper_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} further Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-1)(p-2)+1 over (p-1)^2+1, "
          "plus exact first separators at p=7,8,9")


def check_refined_sample():
    """Check (p-2)^2+1 for denominators through p+1 when p >= 10."""
    fractions = shifts = improved = 0
    for p in range(10, 121):
        t = refined_sample(p)
        assert t == sharper_sample(p) - (p - 2)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The theorem starts at p=10: p=9 fails at this batch.
    seq = farey(10)
    base = [u*refined_sample(9)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (10, 11, 12):
        seq = farey(p + 1)
        for t in range(1, refined_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} refined Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-2)^2+1 over (p-1)(p-2)+1, "
          "plus exact first separators at p=10,11,12")


def check_fifth_sample():
    """Check (p-2)(p-3)+1 for denominators through p+1 when p >= 13."""
    fractions = shifts = improved = 0
    for p in range(13, 121):
        t = fifth_sample(p)
        assert t == refined_sample(p) - (p - 2)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The theorem starts at p=13: p=12 fails at this batch.
    seq = farey(13)
    base = [u*fifth_sample(12)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (13, 14, 15):
        seq = farey(p + 1)
        for t in range(1, fifth_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} fifth-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-2)(p-3)+1 over (p-2)^2+1, "
          "plus exact first separators at p=13,14,15")


def check_sixth_sample():
    """Check (p-3)^2+1 for denominators through p+1 when p >= 17."""
    fractions = shifts = improved = 0
    for p in range(17, 121):
        t = sixth_sample(p)
        assert t == fifth_sample(p) - (p - 3)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The sixth theorem starts at p=17; p=16 fails at this batch.
    seq = farey(17)
    base = [u*sixth_sample(16)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (17, 18, 19):
        seq = farey(p + 1)
        for t in range(1, sixth_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} sixth-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-3)^2+1 over (p-2)(p-3)+1, "
          "plus exact first separators at p=17,18,19")


def check_seventh_sample():
    """Check (p-3)(p-4)+1 for denominators through p+1 when p >= 21."""
    fractions = shifts = improved = 0
    for p in range(21, 121):
        t = seventh_sample(p)
        assert t == sixth_sample(p) - (p - 3)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The seventh theorem starts at p=21; p=20 fails at this batch.
    seq = farey(21)
    base = [u*seventh_sample(20)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (21, 22, 23):
        seq = farey(p + 1)
        for t in range(1, seventh_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} seventh-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-3)(p-4)+1 over (p-3)^2+1, "
          "plus exact first separators at p=21,22,23")


def check_eighth_sample():
    """Check (p-4)^2+1 for denominators through p+1 when p >= 26."""
    fractions = shifts = improved = 0
    for p in range(26, 121):
        t = eighth_sample(p)
        assert t == seventh_sample(p) - (p - 4)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The eighth theorem starts at p=26; p=25 fails at this batch.
    seq = farey(26)
    base = [u*eighth_sample(25)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (26, 27, 28):
        seq = farey(p + 1)
        for t in range(1, eighth_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} eighth-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-4)^2+1 over (p-3)(p-4)+1, "
          "plus exact first separators at p=26,27,28")


def check_ninth_sample():
    """Check (p-4)(p-5)+1 for denominators through p+1 when p >= 31."""
    fractions = shifts = improved = 0
    for p in range(31, 121):
        t = ninth_sample(p)
        assert t == eighth_sample(p) - (p - 4)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The ninth theorem starts at p=31; p=30 fails at this batch.
    seq = farey(31)
    base = [u*ninth_sample(30)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (31, 32, 33):
        seq = farey(p + 1)
        for t in range(1, ninth_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} ninth-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-4)(p-5)+1 over (p-4)^2+1, "
          "plus exact first separators at p=31,32,33")


def check_tenth_sample():
    """Check (p-5)^2+1 for denominators through p+1 when p >= 37."""
    fractions = shifts = improved = 0
    for p in range(37, 121):
        t = tenth_sample(p)
        assert t == ninth_sample(p) - (p - 5)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The tenth theorem starts at p=37; p=36 fails at this batch.
    seq = farey(37)
    base = [u*tenth_sample(36)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (37, 38, 39):
        seq = farey(p + 1)
        for t in range(1, tenth_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} tenth-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-5)^2+1 over (p-4)(p-5)+1, "
          "plus exact first separators at p=37,38,39")


def check_eleventh_sample():
    """Check (p-5)(p-6)+1 for denominators through p+1 when p >= 43."""
    fractions = shifts = improved = 0
    for p in range(43, 121):
        t = eleventh_sample(p)
        assert t == tenth_sample(p) - (p - 5)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The eleventh theorem starts at p=43; p=42 fails at this batch.
    seq = farey(43)
    base = [u*eleventh_sample(42)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (43, 44, 45):
        seq = farey(p + 1)
        for t in range(1, eleventh_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} eleventh-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-5)(p-6)+1 over (p-5)^2+1, "
          "plus exact first separators at p=43,44,45")


def check_twelfth_sample():
    """Check (p-6)^2+1 for denominators through p+1 when p >= 50."""
    fractions = shifts = improved = 0
    for p in range(50, 121):
        t = twelfth_sample(p)
        assert t == eleventh_sample(p) - (p - 6)
        seq = farey(p + 1)
        base = [u*t//q for u, q in seq]
        assert all(x < y for x, y in zip(base, base[1:])), (p, t)
        rates = [Fraction(u, q) for u, q in seq]
        assert [decode(x, t, p + 1) for x in base] == rates
        fractions += len(base)
        for shift in range(4):
            vals = [shift*t + x for x in base]
            assert all(x < y for x, y in zip(vals, vals[1:]))
            assert [decode(x, t, p + 1) for x in vals] == [shift + r for r in rates]
            shifts += len(vals)
        improved += 1
    # The twelfth theorem starts at p=50; p=49 fails at this batch.
    seq = farey(50)
    base = [u*twelfth_sample(49)//q for u, q in seq]
    assert not all(x < y for x, y in zip(base, base[1:]))
    for p in (50, 51, 52):
        seq = farey(p + 1)
        for t in range(1, twelfth_sample(p)):
            base = [u*t//q for u, q in seq]
            assert not all(x < y for x, y in zip(base, base[1:]))
    print(f"{fractions:,} twelfth-sample Farey samples, {shifts:,} shifted samples, "
          f"{improved} improvements of (p-6)^2+1 over (p-5)(p-6)+1, "
          "plus exact first separators at p=50,51,52")


def check():
    rational = optimized = 0
    for h in range(1, 33):
        rates = sorted({Fraction(u, q) for q in range(1, h+1) for u in range(q+1)})
        square = (h-1)**2
        for j in range(square+1, square+2*h+2):
            scores = [a*j//1 for a in rates]
            assert all(x < y for x, y in zip(scores, scores[1:]))
            assert [decode(x, j, h) for x in scores] == rates
            rational += len(scores)

    for r in (2, 4):
        for n in range(2, 2*r+4):
            h = min(n-1, (n*r+r)//(r+1), 2*r)+1
            t = (h-1)**2+1
            dp = table(n, r, 2*t, 2*n*t)
            for m in range(3):
                for s in range(2*n+1):
                    slope = decode(dp[m*t][s*t], t, h)
                    for j in range(t+1):
                        assert dp[m*j][s*j] == slope*j//1
                        optimized += 1

        for p in range(2, 2*r+1):
            j = p*p
            a, b = (table(n, r, j, j) for n in (p, p+1))
            assert a[j][j] == b[j][j] == p*(p-1)
            assert a[p+1][p+1] < b[p+1][p+1]
    print(f"{rational:,} rational decodings, {optimized:,} DP scores")
    check_sample()
    check_sharp_sample()
    check_sharper_sample()
    check_refined_sample()
    check_fifth_sample()
    check_sixth_sample()
    check_seventh_sample()
    check_eighth_sample()
    check_ninth_sample()
    check_tenth_sample()
    check_eleventh_sample()
    check_twelfth_sample()


if __name__ == "__main__":
    check()
