"""OpenAI Codex. Exact tests of the shore lower bounds."""


def replay(limit):
    profiles = 0
    exceptions = []
    for k in range(17, limit+1):
        for j in range(2, (k-5)//6+1):
            for s in range(2, k-2):
                assert s*(k-1-s) > k+2*j-1
            for s in (k-2, k-1):
                if s*(k+1-s) <= k+4*j+7:
                    assert (k, j, s) == (17, 2, 16)
                    exceptions.append((k, j, s))
            profiles += 1
    assert exceptions == [(17, 2, 16)]
    print(profiles, exceptions)


def replay_even_centers(limit):
    """Sieve the even k-sized shore with at least three relevant toggles."""
    profiles = 0
    residuals = []
    for j in range(2, (limit - 5) // 6 + 1):
        for k in range(6*j + 6, min(limit, 6*j + 14) + 1, 2):
            for cut in range((k - 2*j + 1) // 2, 2*j + 8):
                profiles += 1
                missing_max = (2*j + 2*cut - k) // 2
                assert 2*(1 + missing_max) < cut + 1
                assert 4*(cut + 1) > 8 + 2*j + 2*cut
                demand = 3*(cut + 1) - 2*cut
                if demand > 6 + 2*j:
                    continue
                assert (k, cut, missing_max) == (6*j+6, 2*j+3, 0)
                budgets = [(h, ports, extra)
                           for h in range(j+1)
                           for ports in range(7)
                           for extra in range(2*j-h+1)
                           if ports + extra >= demand]
                assert budgets == [(0, 6, 2*j)]
                assert not any(h != 0 or ports != 6 or extra == 0
                               for h, ports, extra in budgets)
                residuals.append(j)
    assert residuals == list(range(2, (limit - 6) // 6 + 1))
    print(f"{profiles} even-center profiles, {len(residuals)} arithmetic "
          "residuals, all excluded by mobile-hole avoidance")


if __name__ == "__main__":
    replay(500)
    replay_even_centers(500)
