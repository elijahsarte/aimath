"""OpenAI Codex. Exact replay for the odd-center and small-toggle counts."""
from itertools import combinations, product


def check_odd_shore():
    cases = 0
    for size in range(1, 8):
        for in_shore in range(size + 1):
            for mobile in range(in_shore + 1):
                for extras in product(range(3), repeat=mobile):
                    for frozen in range(4):
                        missing = in_shore + sum(extras) + frozen
                        palette = size + 1
                        max_cross = 0
                        for anchors in combinations(range(size), mobile):
                            # Permute the anchor slots among the mobile labels
                            # only by their W-membership bits.
                            inside = sum(anchor < in_shore for anchor in anchors)
                            for chosen in combinations(range(mobile), inside):
                                holes = [extras[i] + (i in chosen)
                                         for i in range(mobile)]
                                holes += [1] * (in_shore - inside)
                                holes += [0] * (size-mobile-in_shore+inside)
                                holes.append(frozen)
                                assert sum(holes) == missing
                                max_cross = max(max_cross, sum(x % 2 == 0 for x in holes))
                        required = sum(x > 0 for x in extras) + (frozen >= 2)
                        assert missing + max_cross == palette + 2*required
                        cases += 1
    return cases


def check_three_toggle_budget(limit=35):
    profiles = 0
    extrema = []
    for j in range(2, limit+1):
        for h in range(j):
            # Each row has zero, one, or two heavy incidences.
            for ports in product(range(3), repeat=3):
                for frozen_ports in product(*(range(min(port, h)+1) for port in ports)):
                    if sum(frozen_ports) > 2*h:
                        continue
                    mobile_rows = sum(port == frozen
                                      for port, frozen in zip(ports, frozen_ports))
                    extra = sum(h-frozen for frozen in frozen_ports)
                    extra = min(extra, h) + min(2*(j-h), mobile_rows*(j-h))
                    deficiency = sum(ports) + extra
                    assert deficiency <= 2*j+4
                    if deficiency == 2*j+4:
                        assert h == 2 and ports == (2, 2, 2)
                        assert sorted(frozen_ports) == [0, 2, 2]
                        degrees = [j if frozen == 2 else 4 for frozen in frozen_ports]
                        crossings = [(2*j+6-d) // 2 for d in degrees]
                        if all(d + 2*q == 2*j+6 for d, q in zip(degrees, crossings)):
                            assert sum(crossings) == 2*j+7
                            extrema.append(j)
                    profiles += 1
    assert sorted(set(extrema)) == list(range(4, limit+1, 2))
    return profiles, len(set(extrema))


def check_k_vertex_shore(limit=35):
    profiles = 0
    boundary = 0
    for j in range(2, limit + 1):
        caps = (2*j + 1, 2*j + 2, j + 2, (2*j + 6) // 3)
        for crossing in range(2*j + 6):
            for inside in range(4):
                upper = min(2*j + 4, 2*j - (inside - 1)*crossing + inside**2)
                for double in range(min(crossing, inside*(3 - inside)) + 1):
                    for uncovered in range(crossing - double + 1):
                        # Summing the toggles counts each doubly incident edge
                        # twice and omits the edges avoiding all three vertices.
                        lower = crossing + 3 - 2*double + 2*uncovered
                        profiles += 1
                        if lower > upper:
                            continue
                        assert crossing <= caps[inside]
                        if crossing == 2*j + 2:
                            assert (inside, double, uncovered) == (1, 2, 0)
                            assert lower == upper == 2*j + 1
                            boundary += 1
    assert boundary == limit - 1
    return profiles, boundary


if __name__ == "__main__":
    print("Odd-shore parity profiles:", check_odd_shore())
    print("Three-toggle profiles and extremal even deficits:",
          check_three_toggle_budget())
    print("k-vertex odd-shore budgets and extremal intervals:",
          check_k_vertex_shore())
