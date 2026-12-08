"""Route through two deleted vertices from a four-connected core."""

from forest_stock import retained_excess
from reserve_prices import reserve_path_prices
from six_cut_checks import sites
from square_cut_search import remaining_components
from support_checks import ALL_SITES
from ten_cut_checks import into_core_forest
from wider_cut_targets import robust_core


def double_relay_bound(target, cut, neighbors, excess):
    """Find a core and two relays, with a stock bound below the given excess.

    The first relay must have four neighbors in the four-connected core.
    Seven excess pebbles in the core supply at least four pairs. The
    vertex-capacitated flow to the first relay routes four packets. Two
    moves to the second relay then buy the exit to the target component.
    """
    *detached, main = remaining_components(neighbors, cut)
    if target not in detached:
        raise ValueError("Expected a detached target component")
    second_relays = 0
    for v in sites(target):
        second_relays |= neighbors[v] & cut
    first_relays = 0
    for v in sites(second_relays):
        first_relays |= neighbors[v] & cut
    first_relays = sum(v for v in sites(first_relays) if (neighbors[v] & main).bit_count() >= 4)
    if not first_relays:
        return None
    core = robust_core(main, neighbors, 4)
    if not core:
        return None
    first = next((v for v in sites(first_relays) if (neighbors[v] & core).bit_count() >= 4), None)
    if first is None:
        return None
    second_choices = neighbors[first] & second_relays
    second = second_choices & -second_choices
    occupied = ALL_SITES & ~(target | cut)
    forest = into_core_forest(core, occupied, ALL_SITES ^ target, neighbors)
    if forest is None:
        return None
    prices, _ = reserve_path_prices(target, occupied, ALL_SITES, neighbors)
    caps = {v: price - 1 for v, price in prices.items() if occupied & v}
    bound = retained_excess(forest, core, occupied, caps, excess, 7)
    if bound >= excess:
        return None
    return core, first, second, bound
