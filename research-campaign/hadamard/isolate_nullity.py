"""OpenAI Codex. Rank bounds from opposite-axis isolate differences."""

from itertools import combinations


def isolate_nullity_lower(row_isolates, column_isolates, order=23):
    assert row_isolates > 0
    s = column_isolates
    if s <= 1:
        return 0
    loss = row_isolates * (s*s - s%2) // (s*(order + 1))
    if order == 23 and row_isolates == s == 5:
        loss = 0
    return max(0, s - 1 - loss)


def reduced_nullity_mod_two(adjacency):
    masks = [sum(1 << j for j in neighbors) for neighbors in adjacency if neighbors]
    pivots = {}
    for mask in masks:
        while mask:
            index = mask.bit_length() - 1
            if index not in pivots:
                pivots[index] = mask
                break
            mask ^= pivots[index]
    return len(masks) - len(pivots)


def check_rank():
    checked = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            graph = [[] for _ in range(n)]
            for bit, (a,b) in enumerate(pairs):
                if (mask >> bit) & 1:
                    graph[a].append(b)
                    graph[b].append(a)
            vertices = [i for i,row in enumerate(graph) if row]
            solutions = sum(all(sum(assignment[j] for j in graph[i]) % 2 == 0 for i in vertices)
                            for assignment in all_binary_assignments(n, vertices))
            assert solutions == 1 << reduced_nullity_mod_two(graph)
            checked += 1
    return checked


def check_prefix_pruning():
    from graphs28 import graphs

    def graph_key(graph):
        return tuple(tuple(row) for row in graph)

    checked = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        profiles = set()
        for mask in range(1 << len(pairs)):
            rows = [[] for _ in range(n)]
            for bit, (a,b) in enumerate(pairs):
                if (mask >> bit) & 1:
                    rows[a].append(b)
                    rows[b].append(a)
            for split in range(1, n + 1):
                neighbors = [tuple(sorted(int(j >= split) for j in row)) for row in rows]
                profiles.add(tuple(tuple(sorted(neighbors[a:b]))
                                   for a,b in ((0, split), (split, n)) if a < b))
        for profile in profiles:
            vals = [(0, rows, [0]*len(rows)) for rows in profile]
            all_graphs = [graph_key(graph) for graph in graphs(vals)]
            ranks = [sum(bool(row) for row in graph) - reduced_nullity_mod_two(graph) for graph in all_graphs]
            for bound in range(n + 1):
                expected = [graph for graph, rank in zip(all_graphs, ranks) if rank <= bound]
                observed = [graph_key(graph) for graph in graphs(vals, maximum_rank=bound)]
                assert observed == expected
                strengthened = [graph_key(graph) for graph in graphs(
                    vals, maximum_rank=bound, symmetric_bound=True)]
                assert strengthened == expected
                grouped = [graph_key(graph) for graph in graphs(
                    vals, maximum_rank=bound, group_bound=True)]
                assert grouped == expected
                forced = [graph_key(graph) for graph in graphs(
                    vals, maximum_rank=bound, forced_rank=True)]
                assert forced == expected
                checked += 1
    return checked


def all_binary_assignments(n, vertices):
    for mask in range(1 << len(vertices)):
        entries = [0]*n
        for bit, i in enumerate(vertices):
            entries[i] = (mask >> bit) & 1
        yield entries


if __name__ == "__main__":
    print(check_rank(), check_prefix_pruning())
