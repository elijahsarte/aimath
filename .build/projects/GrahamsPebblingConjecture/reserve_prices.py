"""Find a cheapest delivery along a path using known singleton reserves."""

from heapq import heapify, heappop, heappush

from six_cut_checks import sites


def reserve_path_prices(terminal, occupied, allowed, neighbors):
    """Return pile prices and paths to an extra pebble at a terminal vertex.

    A vertex with available reserve b, needing n pebbles after receiving,
    requires its predecessor to have 2*(n-b). The terminal receives a new
    pebble without using any reserve. All other demands are at least two,
    so extending a route backward cannot decrease its price.
    """
    prices = {v: 1 for v in sites(terminal)}
    parent = {}
    pending = [(1, v) for v in prices]
    heapify(pending)
    while pending:
        cost, v = heappop(pending)
        if prices[v] != cost:
            continue
        reserve = int(bool(occupied & v & ~terminal))
        before = 2 * (cost - reserve)
        for u in sites(neighbors[v] & allowed & ~terminal):
            if u in prices and prices[u] <= before:
                continue
            prices[u] = before
            parent[u] = v
            heappush(pending, (before, u))
    return prices, parent
