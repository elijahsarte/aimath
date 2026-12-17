"""OpenAI Codex. Exact local branch and radial expansion checks."""

from fractions import Fraction as Q

from mobius_complex_quartic import scale
from polynomial_grid import add, mul


def negative_real_count(order, phase_turn):
    first, last = Q(1, 4), Q(3, 4)
    turns = [((phase_turn + j) / order) % 1 for j in range(order)]
    if any(turn in (first, last) for turn in turns):
        return None
    return sum(first < turn < last for turn in turns)


def check_angles():
    checked = 0
    for order in range(1, 41):
        for h in range(100):
            phase = Q(h, 100)
            inside = negative_real_count(order, phase)
            opposite = negative_real_count(order, phase + Q(1, 2))
            if inside is None or opposite is None:
                continue
            assert inside + opposite == order
            if order % 2 == 0:
                assert inside == order // 2
            else:
                adjusted = (phase + Q((order - 1) // 2, 2)) % 1
                extra = Q(1, 4) < adjusted < Q(3, 4)
                assert inside == order // 2 + extra
            checked += 1
    return checked


def check_radial_expansion():
    unit_directions = ((Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)),
                       (Q(-5, 13), Q(12, 13)))
    checked = 0
    for pole in unit_directions:
        for target_inverse_direction in unit_directions:
            target_direction = target_inverse_direction[0], -target_inverse_direction[1]
            for b in (Q(-4, 3), Q(-1, 10), Q(1, 8), Q(3, 7)):
                residue = mul(mul(pole, (Q(0), b)), target_direction)
                first = mul(residue, target_inverse_direction)
                for regular in ((Q(1, 7), Q(-2, 9)), (Q(0), Q(0)), (Q(-5, 3), Q(7, 2))):
                    for t in (Q(-1), Q(0), Q(5, 17)):
                        second = add(mul(first, (Q(0), -t)), mul(first, mul(regular, target_inverse_direction)))
                        radial_second = sum(component**2 for component in first)
                        radial_second += 2*sum(a*r for a, r in zip(pole, second))
                        threshold = -b/2 + mul(regular, target_inverse_direction)[1]
                        assert radial_second == 2*b*(t-threshold)
                        checked += 1
    return checked


if __name__ == "__main__":
    print(f"Verified {check_angles()} exact angular branch counts")
    print(f"Verified {check_radial_expansion()} exact radial expansion comparisons")
