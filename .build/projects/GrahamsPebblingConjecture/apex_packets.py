"""Independent packets with a residual-stock discount at intermediate sites."""


def append_packets(moves, adjacency, distance, source, destination, packets):
    """Append an integer batch along each edge of a shortest path."""
    if not packets:
        return
    while source != destination:
        depth = distance[source][destination]
        following = next(v for v in adjacency[source] if distance[v][destination] == depth - 1)
        moves.append((source, following, packets << (depth - 1)))
        source = following


def discounted_plan(adjacency, distance, root, stock):
    """Buy the missing packets from one distinguished pile using residual donors."""
    sources = tuple((v, n) for v, n in enumerate(stock) if n)
    if not sources:
        return None
    source, stockpile = max(sources, key=lambda site: site[1])
    for merge in range(len(adjacency)):
        direct = []
        discounts = []
        depth = distance[source][merge]
        cost = 1 << depth
        target = 1 << distance[merge][root]
        for v, n in sources:
            if v == source:
                continue
            final_leg = distance[v][merge]
            packets, odd_stock = divmod(n, 1 << final_leg)
            if packets:
                direct.append((v, packets))
                target -= packets
            start_leg = distance[source][v]
            if odd_stock and start_leg + final_leg == depth:
                discounts.append((odd_stock << start_leg, v, (1 << final_leg) - odd_stock))
        target = max(0, target)
        discounts.sort(reverse=True)
        use = discounts[:target]
        if target * cost - sum(save for save, _, _ in use) > stockpile:
            continue
        moves = []
        for v, packets in direct:
            append_packets(moves, adjacency, distance, v, merge, packets)
        for _, v, supplement in use:
            append_packets(moves, adjacency, distance, source, v, supplement)
            append_packets(moves, adjacency, distance, v, merge, 1)
        append_packets(moves, adjacency, distance, source, merge, target - len(use))
        append_packets(moves, adjacency, distance, merge, root, 1)
        return tuple(moves)
    return None
