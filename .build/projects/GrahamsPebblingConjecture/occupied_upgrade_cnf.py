"""Necessary occupied separators after increasing a pile to four."""


def upgraded_sites(formula, stock, graph, root):
    """Supply four at one site while preserving all occupied vertices."""
    possible = {}
    for v, row in enumerate(stock):
        if v == root or v in graph[root]:
            continue
        transfers = []
        for u in graph[v]:
            donor = stock[u]
            for there in range(min(len(row), 4)):
                spend = 2 * (4 - there) + 1
                if spend < len(donor):
                    terms = (-donor[spend],)
                    if there:
                        terms += (-row[there],)
                    transfers.append(terms)
        if len(row) > 4:
            transfers.append((-row[4],))
        if transfers:
            upgraded = formula.new()
            for terms in transfers:
                formula.add(*terms, upgraded)
            possible[v] = upgraded
    return possible


def append_upgrade_separators(formula, stock, graph, root):
    """Require a separator for each upgraded site and root relay.

    Two internally disjoint occupied paths from the upgraded site can
    carry two pebbles to an empty relay. An occupied relay needs one.
    A direct edge from the upgraded site carries two by itself.
    """
    centers = upgraded_sites(formula, stock, graph, root)
    live = tuple(v for v, row in enumerate(stock) if len(row) > 1)
    for relay in graph[root]:
        options = {v: [] for v in centers if relay not in graph[v]}
        for v, flag in centers.items():
            if relay in graph[v]:
                formula.add(-flag)
        near = set(graph[relay])
        for cut in (None, *(w for w in live if w != relay)):
            reach = {w: formula.new() for w in live if w != relay and w != cut}
            for w, found in reach.items():
                if w in near:
                    formula.add(-stock[w][1], found)
                for u in graph[w]:
                    if u in reach:
                        formula.add(-found, -stock[u][1], reach[u])
            for v, witnesses in options.items():
                if v == cut:
                    continue
                blocked = formula.new()
                for u in graph[v]:
                    if u in reach:
                        formula.add(-blocked, -reach[u])
                if cut is None:
                    formula.add(-centers[v], -stock[relay][1], blocked)
                witnesses.append(blocked)
        for v, witnesses in options.items():
            formula.add(-centers[v], *witnesses)
