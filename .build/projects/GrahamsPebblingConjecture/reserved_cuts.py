"""Route detached targets using path reserves and bounded stock profiles."""

from forest_stock import path_prices, retained_excess
from reserve_prices import reserve_path_prices
from six_cut_checks import sites
from square_cut_search import remaining_components
from support_checks import ALL_SITES
from ten_cut_checks import biconnected_from, into_core_forest, largest_relay_block, terminal_solver
from wider_cut_targets import robust_core, split_exit


def bounded_profiles(caps, prices, packets, total):
    """Generate stock excesses with fewer than the required direct packets."""
    length = len(caps)
    mass = [[0] * (packets + 1) for _ in range(length + 1)]
    for i in reversed(range(length)):
        for budget in range(packets + 1):
            mass[i][budget] = max(extra + mass[i + 1][budget - (extra + 1) // prices[i]]
                                  for extra in range(caps[i] + 1) if (extra + 1) // prices[i] <= budget)
    current = [0] * length

    def visit(i, remaining, budget):
        if remaining > mass[i][budget]:
            return
        if i == length:
            yield tuple(current)
            return
        for extra in range(min(caps[i], remaining) + 1):
            added = (extra + 1) // prices[i]
            if added > budget:
                break
            if remaining - extra <= mass[i + 1][budget - added]:
                current[i] = extra
                yield from visit(i + 1, remaining - extra, budget - added)

    yield from visit(0, total, packets)


def three_connected_core(main, neighbors):
    # Checking biconnectivity after each single deletion avoids testing all
    # pairs separately when the main component itself passes.
    if main.bit_count() >= 4 and all((neighbors[v] & main).bit_count() >= 3 for v in sites(main)):
        for v in sites(main):
            kept = main ^ v
            if not biconnected_from(kept & -kept, kept, neighbors):
                break
        else:
            return main
    return robust_core(main, neighbors, 3)


def shallow_outside(core, occupied, cut, neighbors, gates):
    near = sum(v for v in sites(occupied & ~core) if neighbors[v] & core)
    far = occupied & ~(core | near)
    for v in sites(near):
        far &= ~neighbors[v]
    if not far:
        return True
    count = {0: 0}
    for z in sites(cut):
        covered = neighbors[z] & far
        if not covered or not neighbors[z] & core:
            continue
        for reached, used in tuple(count.items()):
            joined = reached | covered
            if used + 1 < count.get(joined, gates + 1):
                count[joined] = used + 1
        if far in count:
            return True
    return False


def verify_profiles(core, target, occupied, forest, neighbors, excess, required, stock_caps):
    core_prices = path_prices(core, ALL_SITES ^ target, neighbors)
    outside = tuple(sorted(sites(occupied & ~core), key=lambda v: (-core_prices[v], stock_caps[v])))
    caps = tuple(min(excess, stock_caps[v] - 1) for v in outside)
    prices = tuple(core_prices[v] for v in outside)
    sink = terminal_solver(target, ALL_SITES ^ core, neighbors, 1)
    checked = 0
    sweep = tuple(reversed(tuple(forest.items())))
    for inside in range(required):
        receive = terminal_solver(core, ALL_SITES ^ target, neighbors, required - inside)
        for extra in bounded_profiles(caps, prices, required - inside - 1, excess - inside):
            stock = dict(zip(outside, (e + 1 for e in extra), strict=True))
            incoming = stock.copy()
            surplus = inside
            for v, parent in sweep:
                sent = incoming.get(v, 0) // 2
                if parent & core:
                    surplus += sent
                elif sent:
                    incoming[parent] = incoming.get(parent, 0) + sent
            if surplus >= required:
                continue
            checked += 1
            if not (sink(stock) or receive(stock)):
                return None
    return checked


def certify_reserved_cut(target, cut, neighbors, excess):
    *detached, main = remaining_components(neighbors, cut)
    if target not in detached:
        raise ValueError("Expected a detached target component")
    occupied = ALL_SITES & ~(target | cut)
    allowed = ALL_SITES ^ target
    border = 0
    for v in sites(target):
        border |= neighbors[v] & cut
    prices, _ = reserve_path_prices(target, occupied, ALL_SITES, neighbors)
    caps = {v: price - 1 for v, price in prices.items() if occupied & v}
    candidates = []
    for z in sites(border):
        block = largest_relay_block(z, occupied | z, neighbors)
        if block.bit_count() < 3 or not block & main:
            continue
        core = block ^ z
        if excess >= 9 and shallow_outside(core, occupied, cut, neighbors, (excess - 9) // 2):
            return 0
        forest = into_core_forest(core, occupied, allowed, neighbors)
        if forest is None:
            continue
        bound = retained_excess(forest, core, occupied, caps, excess, 3)
        if bound < excess:
            return 0
        candidates.append((bound, core, 3, forest))

    core = three_connected_core(main, neighbors)
    if core and any(neighbors[z] & core for z in sites(border)):
        if excess >= 9 and all(neighbors[v] & core for v in sites(occupied & ~core)):
            return 0
        forest = into_core_forest(core, occupied, allowed, neighbors)
        if forest is not None:
            bound = retained_excess(forest, core, occupied, caps, excess, 5)
            if bound < excess:
                return 0
            candidates.append((bound, core, 5, forest))

    larger_core = robust_core(main, neighbors, 4)
    if larger_core and split_exit(larger_core, occupied & ~larger_core, border, neighbors, excess):
        return 0
    for _, core, required, forest in sorted(candidates, key=lambda row: (row[0], row[2])):
        count = verify_profiles(core, target, occupied, forest, neighbors, excess, required, caps)
        if count is not None:
            return count
    raise ValueError(("No reserved cut route", target, cut))
