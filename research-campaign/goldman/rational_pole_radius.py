"""OpenAI Codex. Exact checks of the sharp common reciprocal-pole radius."""

from fractions import Fraction as Q

from rational_denominator_range import weights


def minimum_ratio(gap):
    return Q(2*(2*gap + 1), (gap + 1)*(gap + 2))


def check_radius():
    radius_fifth_power = Q(11, 21)
    assert minimum_ratio(5) == radius_fifth_power
    assert Q(39, 44)**5 > radius_fifth_power
    checked = 0
    for gap in range(1, 81):
        lower_bound = minimum_ratio(gap)
        next_ratio = minimum_ratio(gap + 1) / lower_bound
        assert next_ratio == 1 - Q(2*gap, 2*gap**2 + 7*gap + 3)
        assert next_ratio <= minimum_ratio(gap + 2) / minimum_ratio(gap + 1)
        assert lower_bound**5 >= radius_fifth_power**gap
        for deficit in range(gap):
            for k in (1, 2, 4, 9):
                p, n = k + deficit, k + gap
                transfer, goodman = weights(p, 2*p, k, n)
                assert goodman / transfer == Q(2*k*(n + p), (p + k)*(n + k))
                assert goodman / transfer >= lower_bound
                checked += 1
    transfer, goodman = weights(5, 10, 1, 6)
    assert (transfer, goodman) == (252, 132)
    assert transfer * radius_fifth_power == goodman
    return checked


if __name__ == "__main__":
    print(f"Verified {check_radius()} exact reciprocal-pole radius comparisons")
