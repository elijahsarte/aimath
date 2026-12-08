"""Enumerate minimal rooted demands by reading legal pebbling moves backwards."""

from square_cut_search import square_geometry
from square_paths import distances_from


def backward_requirements(adjacency, root, demand, maximum_mass):
    """Find minimal sufficient stocks up to the supplied total mass.

    The reverse of a move into a positive requirement removes one at the
    destination and adds two at the source. Reversing a move into a zero
    requirement gives a dominated stock. All reverse operations are monotone,
    so discarding dominated stocks preserves every minimal requirement.
    """
    thresholds = [[0] * (maximum_mass + 1) for _ in adjacency]
    frontier = {tuple(demand if v == root else 0 for v in range(len(adjacency)))}
    requirements = []
    for mass in range(demand, maximum_mass + 1):
        following = set()
        for row in sorted(frontier):
            dominated = (1 << len(requirements)) - 1
            for v, q in enumerate(row):
                dominated &= thresholds[v][q]
            if dominated:
                continue
            bit = 1 << len(requirements)
            requirements.append(row)
            for v, q in enumerate(row):
                for amount in range(q, maximum_mass + 1):
                    thresholds[v][amount] |= bit
            if mass < maximum_mass:
                for v, q in enumerate(row):
                    if not q:
                        continue
                    for u in adjacency[v]:
                        earlier = list(row)
                        earlier[v] -= 1
                        earlier[u] += 2
                        following.add(tuple(earlier))
        frontier = following
    return tuple(requirements)


def original_factor_requirements():
    """Return the original factor's exact requirements for up to four pebbles."""
    factor, _ = square_geometry()
    requirements = {}
    for v in range(len(factor)):
        eccentricity = max(distances_from(factor, v))
        if eccentricity not in (2, 3):
            raise ValueError("The verified original-factor demand bounds require eccentricity two or three")
        for demand in range(1, 5):
            limit = 8 * demand if eccentricity == 3 else 4 * demand + 4
            requirements[v, demand] = backward_requirements(factor, v, demand, limit)
    return requirements
