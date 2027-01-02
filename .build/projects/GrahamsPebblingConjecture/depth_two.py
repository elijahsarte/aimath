"""Exhaust the branch inequalities with aggregate fiber masses and charges."""
from functools import cache
from itertools import product


def check(n, k):
    for mass in range(5*n+1):
        for b in range((mass+1)//2, min(mass, (mass+n)//2)+1):
            for children in range((k+4)*n+1):
                available = max(0, children-k*n)
                for t in range(n+1):
                    if b+children <= (k+2)*n+t:
                        continue
                    if b > n+t:
                        assert mass-b >= t and b-t > n
                    else:
                        take = n+2*t-b
                        assert 0 <= take < available
                        assert mass+take >= n+2*t
                for pairs in range(available, available+n+1):
                    full = mass+pairs
                    if full > (k+4)*n:
                        continue
                    # If no direct delivery, swept charge <= n.
                    p = max(0, full-n)
                    if full+children > (k+2)*n+p:
                        assert available > max(0, n-mass)


def layer_floor(n, base, steps):
    if not steps:
        return 0
    d = steps[0]
    return (d if base + d <= n else 0) + layer_floor(n, base + d, steps[1:])


def layer_prefixes(base, steps):
    if not steps:
        return [base]
    return [base] + layer_prefixes(base + steps[0], steps[1:])


def mixed_fee(a, b, scale, rate):
    return max([0] + [scale*x - (scale*layer_floor(x, 0, b) + rate*x)
                      for x in layer_prefixes(0, a)])


@cache
def _budget(a, b, scale, piles, mass):
    return min(mass*r + piles*mixed_fee(a, b, scale, r)
               for r in range(scale + 1))


def budget(a, b, scale, piles, mass):
    return _budget(tuple(a), tuple(b), scale, piles, mass)


def minimizers(a, b, scale, cap):
    piles, mass = cap
    values = [mass*r + piles*mixed_fee(a, b, scale, r)
              for r in range(scale + 1)]
    best = min(values)
    return [r for r, value in enumerate(values) if value == best]


def pair_exact(a, b, scale, c, d):
    return (budget(a, b, scale, c[0] + d[0], c[1] + d[1]) ==
            budget(a, b, scale, *c) + budget(a, b, scale, *d))


def check_pooling():
    caps = [(p, m) for p in range(3) for m in range(4)]
    cases = [([1, 2], [2, 1], 3), ([1], [2, 1], 4),
             ([2, 1], [1, 2, 1], 3)]
    count = gap_count = window_count = common_count = crossed_count = interval_count = touch_count = 0
    for a, b, scale in cases:
        for cap in caps:
            rates = minimizers(a, b, scale, cap)
            assert rates == list(range(rates[0], rates[-1] + 1))
        for length in range(4):
            for xs in product(caps, repeat=length):
                pairwise = all(pair_exact(a, b, scale, c, d)
                               for c in xs for d in xs)
                pooled_cost = budget(a, b, scale,
                                     sum(c[0] for c in xs),
                                     sum(c[1] for c in xs))
                separate = sum(budget(a, b, scale, *c) for c in xs)
                pooled = separate == pooled_cost
                assert pairwise == pooled
                firsts = {c: min(minimizers(a, b, scale, c)) for c in xs}
                lasts = {c: max(minimizers(a, b, scale, c)) for c in xs}
                assert pooled == all(firsts[c] <= lasts[d]
                                     for c in xs for d in xs)
                assert (separate < pooled_cost) == any(lasts[d] < firsts[c]
                                                        for c in xs for d in xs)
                interval_count += 1
                if xs:
                    loss = pooled_cost - separate
                    for c in xs:
                        for d in xs:
                            gap = max(0, firsts[c] - lasts[d])
                            assert gap <= loss
                            gap_count += 1
                    lmax = max(firsts.values())
                    umin = min(lasts.values())
                    for cL in xs:
                        for cU in xs:
                            if firsts[cL] == lmax and lasts[cU] == umin:
                                assert pair_exact(a, b, scale, cL, cU) == pooled
                    pooled_rates = minimizers(a, b, scale,
                                              (sum(c[0] for c in xs),
                                               sum(c[1] for c in xs)))
                    assert pooled_rates[0] >= min(firsts.values())
                    assert pooled_rates[-1] <= max(lasts.values())
                    if lmax == umin:
                        assert pooled_rates == [lmax]
                        touch_count += 1
                    if lmax <= umin:
                        assert pooled_rates[0] == lmax
                        assert pooled_rates[-1] == umin
                        common_count += 1
                    if umin <= lmax:
                        assert pooled_rates[0] >= umin
                        assert pooled_rates[-1] <= lmax
                        crossed_count += 1
                    window_count += 1
                count += 1
    # Sharpness of the endpoint-gap bound.
    a, b, scale = [1, 2], [2, 1], 3
    xs = [(0, 1), (1, 0)]
    assert [minimizers(a, b, scale, c) for c in xs] == [[0], [3]]
    loss = (budget(a, b, scale, 1, 1) -
            sum(budget(a, b, scale, *c) for c in xs))
    assert loss == 3
    return (count, gap_count, window_count, common_count, crossed_count,
            interval_count, touch_count)


if __name__ == "__main__":
    for n in range(1, 17):
        for k in range(1, 7):
            check(n, k)
    print("96 branch parameter pairs passed")
    (pool_cases, gap_cases, window_cases, common_cases, crossed_cases,
     interval_cases, touch_cases) = check_pooling()
    print(pool_cases, "pairwise mixed-budget cases passed")
    print(gap_cases, "pooling gap bounds passed")
    print(window_cases, "pooled minimizer localization cases passed")
    print(common_cases, "overlapping minimizer intervals checked exactly")
    print(crossed_cases, "crossed minimizer intervals checked exactly")
    print(interval_cases, "common-interval exactness cases checked")
    print(touch_cases, "touching-interval unique minimizer cases checked")
