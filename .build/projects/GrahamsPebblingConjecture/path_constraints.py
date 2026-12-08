"""Small input requirements that already solve along a geodesic."""

from functools import cache

from square_paths import distances_from, paths_to_root


@cache
def path_requirements(caps):
    """Minimal positive contributions on a path with the far end included.

    A minimal solution has weight exactly the target weight. Otherwise the
    smallest positive contribution could lose one pebble and still solve.
    Solutions with no contribution at the far end occur on shorter paths.
    """
    if not caps:
        return ()
    counts = [0] * len(caps)

    def visit(i, remaining):
        if i == 0:
            if 1 <= remaining <= caps[0]:
                counts[0] = remaining
                yield tuple(counts)
            return
        price = 1 << i
        for q in range(min(caps[i], remaining // price) + 1):
            counts[i] = q
            yield from visit(i - 1, remaining - q * price)

    return tuple(visit(len(caps) - 1, 1 << len(caps)))


def append_path_constraints(formula, stock, graph, root):
    height = distances_from(graph, root)
    paths = paths_to_root(graph, height, root)
    clauses = set()
    for v, d in enumerate(height):
        if not d:
            continue
        for path in paths(v):
            donors = path[:-1]
            caps = tuple(len(stock[u]) - 1 for u in donors)
            for need in path_requirements(caps):
                clauses.add(tuple(sorted(-stock[u][q] for u, q in zip(donors, need, strict=True) if q)))
    for clause in sorted(clauses):
        formula.add(*clause)
    return len(clauses)


def append_path_arrivals(formula, stock, graph, root):
    """Share thresholds for the amount a geodesic can accumulate at each site.

    If no path reaches the root, take the maximum arrival over paths whose
    distance to the root decreases at each move. A path into a predecessor
    uses only higher levels, so extending it can use the destination stock
    in full. Any arrival above a site's cap can take a final shortest walk.
    """
    height = distances_from(graph, root)
    limit = tuple((1 << d) - 1 for d in height)
    arrives = tuple((0, *(formula.new() for _ in range(cap))) for cap in limit)
    start = len(formula.clauses)
    for v, row in enumerate(arrives):
        for lower, upper in zip(row[1:], row[2:]):
            formula.add(lower, -upper)
        for q, has_stock in enumerate(stock[v][1:], start=1):
            formula.add(-has_stock, row[q])
        for u in graph[v]:
            if height[u] != height[v] + 1:
                continue
            for packets in range(1, limit[u] // 2 + 1):
                sent = arrives[u][2 * packets]
                formula.add(-sent, row[packets])
                for q, has_stock in enumerate(stock[v][1:], start=1):
                    total = packets + q
                    if total > limit[v]:
                        formula.add(-sent, -has_stock)
                        break
                    formula.add(-sent, -has_stock, row[total])
    return len(formula.clauses) - start


def append_arrival_count(formula, available, arrivals):
    """Lower-bound every arrival threshold by a count of available supply."""
    previous = ()
    for i, supply in enumerate(available):
        length = min(len(arrivals) + 1, i + 1)
        if i + 1 == len(available):
            current = arrivals[:length] + (0,) * max(0, length - len(arrivals))
        else:
            current = tuple(formula.new() for _ in range(length))
        if current[0]:
            formula.add(-supply, current[0])
        else:
            formula.add(-supply)
        for j, earlier in enumerate(previous):
            if current[j]:
                formula.add(-earlier, current[j])
            else:
                formula.add(-earlier)
            if j + 1 < length:
                if current[j + 1]:
                    formula.add(-earlier, -supply, current[j + 1])
                else:
                    formula.add(-earlier, -supply)
        previous = current


def append_layered_arrivals(formula, stock, graph, root, *, side_supply=False):
    """Continue one higher-layer delivery and add direct moves from its peers.

    A delivery to the chosen parent uses no other site in that parent's
    layer. The other parents' initial stocks are therefore still available.
    """
    height = distances_from(graph, root)
    arrivals = tuple((0, *(formula.new() for _ in range((1 << d) - 1))) for d in height)
    start = len(formula.clauses)
    for v, row in enumerate(arrivals):
        for lower, upper in zip(row[1:], row[2:]):
            formula.add(lower, -upper)
        parents = tuple(u for u in graph[v] if height[u] == height[v] + 1)
        if not parents:
            for q, on_site in enumerate(stock[v][1:], start=1):
                formula.add(-on_site, row[q])
            continue
        for primary in parents:
            available = (stock[v][1:] + arrivals[primary][2::2] +
                         tuple(pair for u in parents if u != primary for pair in stock[u][2::2]))
            append_arrival_count(formula, available, row[1:])
    if side_supply:
        for v, row in enumerate(arrivals):
            # Stock in the same or a lower layer is unused by the delivery to v.
            # After adding these moves, a shortest walk can cross any emptied site.
            direct = tuple(pair for u in graph[v] if height[u] <= height[v]
                           for pair in stock[u][2::2])
            if direct:
                formula.at_most(row[1:] + direct, len(row) - 1)
    return len(formula.clauses) - start
