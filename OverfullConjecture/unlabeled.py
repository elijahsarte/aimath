"""Unlabeled augmentation for the finite overfull equivalence."""
from itertools import combinations
from overfull_checks import edge_coloring, verify_coloring, overfull_witness


def canonical(rows):
    """Individualize a vertex of the first nonsingleton equitable cell."""
    def search(cells):
        masks = [sum(1 << i for i in c) for c in cells]
        while True:
            refined = []
            for cell in cells:
                if len(cell) == 1:
                    refined.append(cell)
                    continue
                groups = {}
                for i in cell:
                    key = tuple((rows[i] & m).bit_count() for m in masks)
                    groups.setdefault(key, []).append(i)
                refined.extend(groups[k] for k in sorted(groups))
            if len(refined) == len(cells):
                break
            cells = refined
            masks = [sum(1 << i for i in c) for c in cells]
        for j, cell in enumerate(cells):
            if len(cell) > 1:
                choices = []
                for i in cell:
                    # Transpositions of equal open or closed neighborhoods.
                    if any((rows[i] ^ rows[k]) & ~((1 << i) | (1 << k)) == 0
                           for k in choices):
                        continue
                    choices.append(i)
                return min(search(cells[:j]+[[i], [k for k in cell if k != i]]
                                  + cells[j+1:]) for i in choices)
        order = [c[0] for c in cells]
        return tuple(sum(((rows[i] >> k) & 1) << j for j, k in enumerate(order))
                     for i in order)

    return search([list(range(len(rows)))])


def extend(graphs, n):
    # Delete a minimum-degree vertex. Its neighbors include all vertices
    # of degree d-1 in the parent, whose other degrees are at least d.
    for g in graphs:
        deg = [r.bit_count() for r in g]
        for d in range(min(deg, default=-1)+2):
            forced = [i for i, k in enumerate(deg) if k < d]
            if len(forced) > d:
                continue
            for extra in combinations([i for i in range(n) if i not in forced],
                                      d-len(forced)):
                mask = sum(1 << i for i in (*forced, *extra))
                yield canonical(tuple(r | (((mask >> i) & 1) << n)
                                      for i, r in enumerate(g)) + (mask,))


def check(g):
    n = len(g)
    d = max(r.bit_count() for r in g)
    if 3*d <= n:
        return
    edges = [(i, j) for i, j in combinations(range(n), 2) if g[i] >> j & 1]
    if overfull_witness(n, edges, d) is None:
        colors = edge_coloring(n, edges, d)
        assert colors is not None and verify_coloring(n, edges, d, colors), g


if __name__ == "__main__":
    graphs = {()}
    for n, count in enumerate((1, 2, 4, 11, 34, 156, 1044, 12346, 274668)):
        graphs = set(extend(graphs, n))
        assert len(graphs) == count
        for g in graphs:
            check(g)
        print(n+1, len(graphs), flush=True)
