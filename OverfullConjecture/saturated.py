"""Reduction at order ten to saturated graphs and small contracted stars."""
from itertools import combinations, combinations_with_replacement
from overfull_checks import edge_coloring, verify_coloring, overfull_witness
from unlabeled import extend


def contracted(d, size):
    # A simple outside graph with a single extra vertex of arbitrary multiplicities.
    graphs = {()}
    count = 0
    for n in range(size):
        graphs = set(extend(graphs, n))
    for g in graphs:
        edges = [(i, j) for i, j in combinations(range(size), 2) if g[i] >> j & 1]

        def visit(i, left):
            if i == size:
                if overfull_witness(size+1, edges, d) is None:
                    colors = edge_coloring(size+1, edges, d)
                    assert colors is not None and verify_coloring(size+1, edges, d, colors)
                    return 1
                return 0
            total = 0
            mark = len(edges)
            for a in range(min(left, d-g[i].bit_count())+1):
                total += visit(i+1, left-a)
                edges.append((i, size))
            del edges[mark:]
            return total

        count += visit(0, d)
    return count


def saturated(n, d, low):
    # All vertices below d form a clique. Prescribe the remaining edges.
    l = len(low)
    edges = list(combinations(range(l), 2))
    need = [x-l+1 for x in low]+[d]*(n-l)
    if sum(need) % 2 or sum(need[:l]) > (n-l)*d:
        return
    past = [0]*n

    def build(i):
        if i == n:
            yield tuple(edges)
            return
        first = max(i+1, l)
        cells = {}
        for j in range(first, n):
            if need[j]:
                cells.setdefault(past[j], []).append(j)
        groups = list(cells.values())
        available = sum(map(len, groups))

        def choose(a, left, remaining):
            if left > remaining:
                return
            if a == len(groups):
                if all(need[j] <= n-i-2 for j in range(i+1, n)):
                    yield from build(i+1)
                return
            group = groups[a]
            rest = remaining-len(group)
            for amount in range(max(0, left-rest), min(left, len(group))+1):
                for j in group[:amount]:
                    edges.append((i, j))
                    need[j] -= 1
                    past[j] |= 1 << i
                yield from choose(a+1, left-amount, rest)
                for j in group[:amount]:
                    edges.pop()
                    need[j] += 1
                    past[j] ^= 1 << i

        yield from choose(0, need[i], available)

    yield from build(0)


def scan(n, d):
    count = 0
    for l in range(d+1):
        for low in combinations_with_replacement(range(max(0, l-1), d), l):
            for edges in saturated(n, d, low):
                if any(len(edges)-degree > d*((n-1)//2) for degree in low):
                    count += 1
                    continue
                if d >= 6 and overfull_witness(n, edges, d) is not None:
                    count += 1
                    continue
                colors = edge_coloring(n, edges, d)
                if colors is None:
                    assert overfull_witness(n, edges, d) is not None
                else:
                    assert verify_coloring(n, edges, d, colors)
                count += 1
    return count


if __name__ == "__main__":
    for d in range(4, 10):
        stars = sum(contracted(d, 10-s) for s in range(5, 10, 2) if s > d)
        print(d, stars, scan(10, d), flush=True)
