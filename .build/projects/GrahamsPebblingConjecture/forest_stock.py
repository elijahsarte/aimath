"""Bound the excess held by a fixed forest using integer stock limits."""

from six_cut_checks import sites


def path_prices(terminal, allowed, neighbors):
    """The cheapest direct pile that sends a pebble to the terminal set."""
    prices = {v: 1 for v in sites(terminal)}
    layer = seen = terminal
    price = 1
    while layer:
        following = 0
        for v in sites(layer):
            following |= neighbors[v]
        layer = following & allowed & ~seen
        price *= 2
        for v in sites(layer):
            prices[v] = price
        seen |= layer
    return prices


def combine_children(left, right, limit):
    best = [-1] * (limit + 1)
    for i, earlier in enumerate(left):
        if earlier < 0:
            continue
        for j, later in enumerate(right[:limit + 1 - i]):
            if later >= 0:
                best[i + j] = max(best[i + j], earlier + later)
    return best


def retained_excess(forest, core, occupied, stock_caps, excess, required):
    """Bound initial excess if the swept core has fewer than required extra pebbles.

    Each subtree table gives the maximum initial excess for a specified number
    of packets sent by its root. A node with incoming packets i and outgoing
    packets j can hold at most 2*j+1-i initially, subject to its stock cap.
    For a placement with excess E, every edge sends at most E packets because
    occupied locations reserve one baseline pebble and holes have no baseline.
    """
    arrivals = {}
    for v, parent in reversed(tuple(forest.items())):
        incoming = arrivals.pop(v, (0,))
        base = int(bool(occupied & v))
        upper = min(excess + base, stock_caps.get(v, excess + base)) if base else 0
        sent_excess = [-1] * (excess + 1)
        for i, subtree in enumerate(incoming):
            if subtree < 0:
                continue
            for sent in range((i + base) // 2, min(excess, (i + upper) // 2) + 1):
                stock = min(upper, 2 * sent + 1 - i)
                if stock >= base:
                    sent_excess[sent] = max(sent_excess[sent], subtree + stock - base)
        joins_core = bool(parent & core)
        receiver = 0 if joins_core else parent
        limit = required - 1 if joins_core else excess
        arrivals[receiver] = combine_children(arrivals.get(receiver, (0,)), sent_excess, limit)
    core_arrivals = arrivals.pop(0, (0,))
    if arrivals:
        raise ValueError("Forest must list each parent before its children")
    return max((held + required - 1 - sent for sent, held in enumerate(core_arrivals) if held >= 0),
               default=-1)
