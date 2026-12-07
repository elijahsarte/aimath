"""Find and replay certificates using distance-decreasing pebbling moves."""


def geodesic_move_plan(adjacency, distance, root, stock, effort=30_000):
    """Work backward from the target, buying each deficit from farther neighbors."""
    heights = distance[root]
    depth = max(heights)
    order = tuple(sorted(range(len(adjacency)), key=heights.__getitem__))
    weights = tuple(1 << (depth - height) for height in heights)
    support = tuple(v for v, q in enumerate(stock) if q)
    upper = tuple(sum(stock[v] * weights[v] for v in support
                      if heights[v] == heights[u] + distance[u][v]) // weights[u]
                  for u in range(len(adjacency)))
    farther = tuple(tuple(v for v in row if heights[v] == heights[u] + 1)
                    for u, row in enumerate(adjacency))
    demand = [0] * len(adjacency)
    demand[root] = 1
    moves = []

    def visit(i, slack):
        nonlocal effort
        effort -= 1
        while i < len(order) and demand[order[i]] == 0:
            v = order[i]
            slack -= stock[v] * weights[v]
            i += 1
        if slack < 0 or effort < 0:
            return False
        if i == len(order):
            return True
        u = order[i]
        deficit = demand[u] - stock[u]
        if deficit <= 0:
            return visit(i + 1, slack + deficit * weights[u])

        choices = sorted((v for v in farther[u] if upper[v] >= demand[v] + 2),
                         key=lambda v: (stock[v] > 0, upper[v] - demand[v]), reverse=True)

        def purchase(j, missing):
            if not missing:
                return visit(i + 1, slack)
            if j == len(choices) or effort < 0:
                return False
            v = choices[j]
            for packets in range(min(missing, (upper[v] - demand[v]) // 2), -1, -1):
                demand[v] += 2 * packets
                if packets:
                    moves.append((v, u, packets))
                if purchase(j + 1, missing - packets):
                    return True
                if packets:
                    moves.pop()
                demand[v] -= 2 * packets
            return False

        return purchase(0, deficit)

    potential = sum(stock[v] * weights[v] for v in support)
    if not visit(0, potential - weights[root]):
        return None
    return tuple(sorted(moves, key=lambda move: heights[move[0]], reverse=True))


def replay_plan(adjacency, root, stock, moves):
    """Check a move certificate using just adjacency and integer pile counts."""
    state = list(stock)
    for source, destination, packets in moves:
        if (not 0 <= source < len(adjacency) or destination not in adjacency[source] or packets <= 0
                or state[source] < 2 * packets):
            raise ValueError(("Illegal batch of moves", source, destination, packets))
        state[source] -= 2 * packets
        state[destination] += packets
    if not state[root]:
        raise ValueError(("The moves miss the target", root, moves))
