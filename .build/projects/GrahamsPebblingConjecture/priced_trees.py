"""Build move certificates that spend one large pile across branches."""

from dataclasses import dataclass
from random import Random

from apex_packets import append_packets


@dataclass(frozen=True)
class Offer:
    vertex: int
    cost: int
    children: tuple = ()


def priced_tree_plan(adjacency, distance, root, stock, trials=48):
    """Find a discounted route, or leave the placement for another checker.

    A retained offer consumes a disjoint set of initial auxiliary pebbles.
    Any missing input can be bought independently from the source pile.
    Only the chosen root offer is expanded into moves.
    """
    if stock[root]:
        return ()
    apex = max(range(len(stock)), key=stock.__getitem__)
    heights = distance[root]
    order = tuple(sorted(range(len(stock)), key=heights.__getitem__, reverse=True))
    price = tuple(1 << d for d in distance[apex])
    parents = tuple(tuple(w for w in neighbors if heights[w] + 1 == heights[v])
                    for v, neighbors in enumerate(adjacency))
    rng = Random(20261207)

    def replay_offer(offer, moves):
        if offer.children:
            first, second = offer.children
            replay_offer(first, moves)
            replay_offer(second, moves)
            moves.append((first.vertex, offer.vertex, 1))
        elif offer.cost:
            append_packets(moves, adjacency, distance, apex, offer.vertex, 1)

    for _ in range(trials):
        offers = [[] for _ in stock]
        for v in order:
            if v != apex:
                offers[v].extend(Offer(v, 0) for _ in range(stock[v]))
            supply = sorted(offers[v], key=lambda offer: offer.cost)
            if v == root:
                if supply and supply[0].cost <= stock[apex]:
                    moves = []
                    replay_offer(supply[0], moves)
                    return tuple(moves)
                break
            if len(supply) % 2:
                supply.append(Offer(v, price[v]))
            for left, right in zip(supply[::2], supply[1::2], strict=True):
                destination = rng.choice(parents[v])
                cost = left.cost + right.cost
                if cost < price[destination]:
                    offers[destination].append(Offer(destination, cost, (left, right)))
    return None
