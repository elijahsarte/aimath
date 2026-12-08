"""Route through two deleted vertices from a four-connected core."""

from functools import cache

from forest_stock import retained_excess
from reserve_prices import reserve_path_prices
from reserved_cuts import verify_profiles
from six_cut_checks import sites
from square_cut_search import remaining_components
from support_checks import ALL_SITES
from ten_cut_checks import into_core_forest
from wider_cut_targets import robust_core


def double_relay_forest(target, cut, neighbors):
    *detached, main = remaining_components(neighbors, cut)
    if target not in detached:
        raise ValueError("Expected a detached target component")
    second_relays = 0
    for v in sites(target):
        second_relays |= neighbors[v] & cut
    first_relays = 0
    for v in sites(second_relays):
        first_relays |= neighbors[v] & cut
    candidates = tuple(v for v in sites(first_relays) if (neighbors[v] & main).bit_count() >= 4)
    if not candidates:
        return None
    core = robust_core(main, neighbors, 4)
    if not core:
        return None
    first = next((v for v in candidates if (neighbors[v] & core).bit_count() >= 4), None)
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
    return core, first, second, first_relays, occupied, forest, caps


def double_relay_bound(target, cut, neighbors, excess):
    """Find a four-connected feeding core with a stock bound below the given excess."""
    context = double_relay_forest(target, cut, neighbors)
    if context is None:
        return None
    core, first, second, _, occupied, forest, caps = context
    bound = retained_excess(forest, core, occupied, caps, excess, 7)
    if bound >= excess:
        return None
    return core, first, second, bound


def certify_double_relay(target, cut, neighbors, excess):
    """Verify a cut through its feeding forest or two independent donors."""
    context = double_relay_forest(target, cut, neighbors)
    if context is None:
        return None
    core, _, _, first_relays, occupied, forest, caps = context
    if retained_excess(forest, core, occupied, caps, excess, 7) < excess:
        return 0

    @cache
    def bounded_with_smaller_pile(v, threshold):
        reduced = caps | {v: threshold - 1}
        return retained_excess(forest, core, occupied, reduced, excess, 7) < excess

    for relay in sites(first_relays):
        donors = tuple(sites(neighbors[relay] & occupied & ~core))
        for i, u in enumerate(donors):
            for v in donors[i + 1:]:
                for p, q in ((2, 6), (4, 4), (6, 2)):
                    # Keeping both threshold stocks would send four pebbles to this relay.
                    if (caps[u] >= p and caps[v] >= q and bounded_with_smaller_pile(u, p)
                            and bounded_with_smaller_pile(v, q)):
                        return 0
    return verify_profiles(core, target, occupied, forest, neighbors, excess, 7, caps)
