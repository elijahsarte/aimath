"""Decode a pooled capacity rate from a single late integer observation."""

from fractions import Fraction

from star_pooling_checks import table


def proven_separator(horizon):
    """First batch above the safe quadratic guard for every later batch."""
    return (horizon - 1)**2 + 1


def exact_samples(horizon):
    """Single-batch separators proved at the exact stated denominator bound."""
    p = horizon - 1
    out = []
    if p >= 3:
        out.append(sample(p))
    if p >= 5:
        out.append(sharp_sample(p))
    if p >= 7:
        out.append(sharper_sample(p))
    if p >= 10:
        out.append(refined_sample(p))
    if p >= 13:
        out.append(fifth_sample(p))
    if p >= 17:
        out.append(sixth_sample(p))
    if p >= 21:
        out.append(seventh_sample(p))
    if p >= 26:
        out.append(eighth_sample(p))
    if p >= 31:
        out.append(ninth_sample(p))
    if p >= 37:
        out.append(tenth_sample(p))
    if p >= 43:
        out.append(eleventh_sample(p))
    if p >= 50:
        out.append(twelfth_sample(p))
    return out


def decode(score, batch, horizon):
    """Return the unique compatible rate with denominator at most horizon."""
    if score < 0 or horizon < 1:
        raise ValueError("need a nonnegative score and a sufficiently late batch")
    if batch < proven_separator(horizon) and batch not in exact_samples(horizon):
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


def check_decoder_guard():
    """Check the safe quadratic guard and the exact-sample exception."""
    assert proven_separator(6) == 26 and 25 < proven_separator(6)
    # Horizon 6, batch 25: 4/5 and 5/6 both floor to 20. A decoder that
    # treated a larger batch as safe would return 4/5 for the score of 5/6.
    assert 4*25//5 == 5*25//6 == 20
    for score in (0, 20):
        try:
            decode(score, 25, 6)
        except ValueError:
            pass
        else:
            raise AssertionError(("horizon 6 batch 25 must be rejected", score))
    # Exact single-batch samples remain accepted at their own horizon.
    for h in (6, 8, 11, 14, 18, 22, 27, 32, 38, 44, 51):
        seq = farey(h)
        rates = [Fraction(u, q) for u, q in seq]
        for t in exact_samples(h):
            assert [decode(u*t//q, t, h) for u, q in seq] == rates
    print("decoder guard: horizon 6 batch 25 rejected; exact samples accepted")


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
    check_decoder_guard()


if __name__ == "__main__":
    check()
