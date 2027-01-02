"""Necessary vertex-capacity cuts at two-step relays."""

from square_paths import distances_from


def append_relay_cut(formula, stock, graph, relay, demand):
    """Require a cut that blocks enough occupied routes into the relay.

    At an occupied vertex that belongs to several routes, reserve two pebbles
    per route. A single route through a vertex uses one pebble. The terminal
    stock is kept for the final delivery.
    """
    live = tuple(v for v, row in enumerate(stock) if v != relay and len(row) > 1)
    before = {v: formula.new() for v in live}
    after = {v: formula.new() for v in live}
    charges = list(stock[relay][1:demand + 1])

    for v in live:
        row = stock[v]
        formula.add(-after[v], row[1])
        for floor in row[2:2 * demand + 1:2]:
            charge = formula.new()
            formula.add(-floor, before[v], charge)
            charges.append(charge)

        capacities = (row[1], *row[4:2 * demand + 1:2])
        for floor in capacities:
            charge = formula.new()
            formula.add(-floor, -before[v], after[v], charge)
            charges.append(charge)

        for w in graph[v]:
            if w == relay:
                formula.add(-after[v])
            elif w in before:
                formula.add(-after[v], -stock[w][1], before[w])

    formula.at_most(tuple(charges), demand - 1)


def append_relay_capacity_caps(formula, stock, graph, root):
    distance = distances_from(graph, root)
    for relay, length in enumerate(distance):
        if length == 2:
            append_relay_cut(formula, stock, graph, relay, 1 << length)
