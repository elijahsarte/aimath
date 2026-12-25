"""Exact total collection threshold for independent complete-chain fibers."""

from itertools import product

from layer_capacity_checks import oracle, quota_certificate, rooted_number


def collection_threshold(widths, source_width, fibers, quota):
    """Guarantee quota in total across the designated roots."""
    if fibers < 1:
        raise ValueError("at least one fiber required")
    slack = rooted_number(widths, 1, source_width) - 1
    return (fibers - 1) * slack + rooted_number(widths, quota, source_width)


def clique_threshold(widths, source_width, order, quota=1):
    """Exact two-stage threshold for any universal target."""
    if order < 1 or quota < 1:
        raise ValueError("positive order and quota required")
    if order == 1:
        return rooted_number(widths, quota, source_width)
    return (rooted_number(widths, 1, source_width)
            + (order - 2) * (rooted_number(widths, 2, source_width) - 1)
            + rooted_number(widths, 2 * quota, source_width) - 1)


def check_universal(widths, m, costs):
    # Every failing vector has root < quota and other entries < 2*quota.
    count = 0
    for order in range(2, 6):
        for complete in (False, True):
            best = oracle((), reverse=True, cliques=complete, source_width=order-1)
            for quota in range(1, len(costs)//2 + 1):
                failure = -1
                for leaves in product(range(2*quota), repeat=order-1):
                    for root in range(quota):
                        state = (*leaves, root)
                        delivered = best(state)
                        assert delivered == root + sum(x//2 for x in leaves)
                        if delivered < quota:
                            failure = max(failure, sum(costs[x] for x in state))
                assert failure + 1 == clique_threshold(widths, m, order, quota)
                count += 1
            best.cache_clear()
    return count


def compositions(total, n):
    if n == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for tail in compositions(total - x, n - 1):
            yield (x, *tail)


def check():
    cases = states = universal = 0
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
        universal += check_universal(widths, m, costs)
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
    print(f"{states} single-fiber configurations, {cases} collection and {universal} star/clique quota checks plus 25 clique thresholds passed")


if __name__ == "__main__":
    check()
