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
