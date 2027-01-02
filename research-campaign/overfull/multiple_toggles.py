"""OpenAI Codex. Exact scalar checks for repeated toggle inequalities."""

from itertools import combinations_with_replacement, product


def check_deficiency_budgets(limit=35):
    cases = 0
    row_types = [(ports, frozen) for ports in range(3)
                 for frozen in range(ports + 1)]
    for size in range(3, 7):
        for rows in combinations_with_replacement(row_types, size):
            ports = sum(port for port, _ in rows)
            frozen_ports = sum(frozen for _, frozen in rows)
            largest_frozen_row = max(frozen for _, frozen in rows)
            mobile_rows = sum(port == frozen for port, frozen in rows)
            for j in range(2, limit + 1):
                for h in range(largest_frozen_row, j):
                    if frozen_ports > 2*h:
                        continue
                    frozen_extras = min(h, size*h - frozen_ports)
                    mobile_extras = min(2, mobile_rows)*(j - h)
                    deficiency = ports + frozen_extras + mobile_extras
                    cap = 2*size + 2*j - 2
                    assert deficiency <= cap
                    if deficiency == cap:
                        assert h == 2 and ports == 2*size and mobile_rows == 2
                    cases += 1
    return cases


def check_four_toggle_shores(limit=35):
    cases = 0
    exceptions = []
    for j in range(2, limit + 1):
        caps = (min(j + 1, 2*j - 4), j + 1, (2*j + 8) // 3,
                (2*j + 11) // 4, (2*j + 12) // 5)
        for crossing in range(j + 6):
            for inside in range(5):
                missing_cap = 2*j - (inside - 1)*crossing + inside**2
                upper = min(2*j + 6, missing_cap)
                max_double = min(inside*(4 - inside), crossing)
                for double in range(max_double + 1):
                    for uncovered in range(crossing - double + 1):
                        lower = 2*crossing + 4 - 2*double + 2*uncovered
                        cases += 1
                        if lower > upper:
                            continue
                        assert crossing <= caps[inside]
                        if crossing > j + 1:
                            assert (j, crossing, inside, double, uncovered) == (2, 4, 2, 4, 0)
                            assert lower == upper == 4
                            exceptions.append((j, crossing))
    assert exceptions == [(2, 4)]
    return cases



def check_parametric_shore_caps(max_toggles=12, max_j=80):
    """Replay the two simultaneous cut bounds for a k-vertex odd shore."""
    cases = 0
    for r in range(4, max_toggles + 1):
        for j in range(2, max_j + 1):
            for inside in range(r + 1):
                lower_const = r - 2 * inside * (r - inside)
                upper1 = 2 * r + 2 * j - 2
                cases += 1
                for crossing in range(0, 2 * j + 2 * r + 20):
                    lower = (r - 2) * crossing + lower_const
                    upper2 = 2 * j - (inside - 1) * crossing + inside**2
                    if lower <= min(upper1, upper2):
                        cap1 = (r + 2 * j - 2 + 2 * inside * (r - inside)) // (r - 2)
                        cap2 = (2 * j - r + 2 * inside * r - inside**2) // (r + inside - 3)
                        assert crossing <= min(cap1, cap2)
    return cases


def check_exception_colors():
    palette = range(6)
    cases = [0, 0]
    for top_left, top_right, lower_left, lower_right in product(palette, repeat=4):
        left = {top_left, lower_left}
        right = {top_right, lower_right}
        if len(left) != 2 or len(right) != 2:
            continue
        if top_left == top_right or lower_left == lower_right:
            continue
        for missing_left in set(palette) - left:
            for missing_right in set(palette) - right:
                if right - (left | {missing_left}) or left - (right | {missing_right}):
                    continue
                if left == right:
                    assert len(left | right) == 2
                    cases[0] += 1
                else:
                    assert len(left | right) == 3
                    assert right - left == {missing_left}
                    assert left - right == {missing_right}
                    cases[1] += 1
    assert min(cases) > 0
    return tuple(cases)


if __name__ == "__main__":
    print("Grouped deficiency budgets:", check_deficiency_budgets())
    print("Four-toggle odd shore budgets:", check_four_toggle_shores())
    print("Parametric odd-shore cap profiles:", check_parametric_shore_caps())
    print("Exceptional proper center colorings:", check_exception_colors())
