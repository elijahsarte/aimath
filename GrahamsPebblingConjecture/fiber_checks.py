"""Exact total collection threshold for independent complete-chain fibers."""

from itertools import product

from layer_capacity_checks import oracle, quota_certificate, rooted_number


def collection_threshold(widths, source_width, fibers, quota):
    """Guarantee quota in total across the designated roots."""
    if fibers < 1:
        raise ValueError("at least one fiber required")
    slack = rooted_number(widths, 1, source_width) - 1
    return (fibers - 1) * slack + rooted_number(widths, quota, source_width)


def clique_threshold(widths, source_width, order):
    """Exact two-stage threshold when the second factor is a clique."""
    if order < 1:
        raise ValueError("positive clique order required")
    return (rooted_number(widths, 1, source_width)
            + (order - 1) * (rooted_number(widths, 2, source_width) - 1))


def compositions(total, n):
    if n == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for tail in compositions(total - x, n - 1):
            yield (x, *tail)


def check():
    cases = states = 0
    for widths, m, limit in [((), 3, 5), ((1,), 2, 4), ((5,), 1, 3),
                             ((1, 1), 1, 3), ((2,), 1, 4)]:
        best = oracle(widths, reverse=True, cliques=True, source_width=m)
        # Enumerate through the first total at which even the weakest
        # configuration reaches limit. Deleting pebbles preserves failure.
        costs = [-1] * limit
        for total in range(100):
            weakest = limit
            for state in compositions(total, m + sum(widths) + 1):
                weakest = min(weakest, best(state))
                states += 1
            if weakest == limit:
                break
            for k in range(weakest, limit):
                costs[k] = total
        else:
            raise AssertionError("enumeration bound exhausted")

        # A clique move oracle independently tests every possible failing
        # output vector. Any coordinate above one already suffices.
        for order in range(2, 7):
            clique = oracle((), reverse=True, cliques=True, source_width=order-1)
            failure = max(sum(costs[u] for u in vector)
                          for vector in product(range(3), repeat=order)
                          if clique(vector) == 0)
            assert failure + 1 == clique_threshold(widths, m, order)
        combined = costs.copy()
        for n in range(1, 9):
            for k, failure in enumerate(combined):
                threshold = collection_threshold(widths, m, n, k + 1)
                assert failure + 1 == threshold
                mass = deliveries = 0
                for q in [k + 1] + [1] * (n - 1):
                    _, rows = quota_certificate(widths, q, m)
                    state = tuple(x for row in rows for x in row)
                    mass += sum(state)
                    deliveries += best(state)
                assert (mass, deliveries) == (failure, k)
                cases += 1
            combined = [max(combined[k-i] + costs[i] for i in range(k+1))
                        for k in range(limit)]
        best.cache_clear()
    assert collection_threshold((5,), 1, 3, 3) == 24
    assert clique_threshold((5,), 1, 3) == 23
    print(f"{states} single-fiber configurations, {cases} collection and 25 clique thresholds passed")


if __name__ == "__main__":
    check()
