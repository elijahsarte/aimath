"""Order eleven, maximum degree eight through ten."""
from itertools import combinations, combinations_with_replacement
from saturated import saturated
from overfull_checks import verify_coloring


def tight_complements(d):
    # Complement has 55-5d edges and minimum degree 10-d.
    def sequences(n, total, cap):
        if not n:
            if total == 0:
                yield ()
            return
        for x in range((total+n-1)//n, min(cap, total-(n-1)*(10-d))+1):
            for tail in sequences(n-1, total-x, x):
                yield (x,)+tail

    def build(i):
        if i == 11:
            yield tuple(sorted(complete-missing))
            return
        groups = {}
        for j in range(i+1, 11):
            if need[j]:
                groups.setdefault((need[j], past[j]), []).append(j)
        cells = list(groups.values())

        def choose(k, left):
            if not left:
                if all(need[j] <= 9-i for j in range(i+1, 11)):
                    yield from build(i+1)
                return
            if k == len(cells):
                return
            cell = cells[k]
            for a in range(min(left, len(cell))+1):
                for j in cell[:a]:
                    need[j] -= 1
                    past[j] += 1 << i
                    missing.add((i, j))
                yield from choose(k+1, left-a)
                for j in cell[:a]:
                    need[j] += 1
                    past[j] -= 1 << i
                    missing.remove((i, j))
        yield from choose(0, need[i])

    complete = set(combinations(range(11), 2))
    past = [0]*11
    missing = set()
    for seq in sequences(11, 110-10*d, 10):
        need = list(seq)
        yield from build(0)


def slack(d):
    for l in range(d+1):
        for low in combinations_with_replacement(range(max(0, l-1), d), l):
            if l*d-sum(low) > d:
                yield from saturated(11, d, low)


def factor(edges, d):
    graph = [0]*11
    for a, b in edges:
        graph[a] |= 1 << b
        graph[b] |= 1 << a
    colors = {}

    def solve(k):
        total = sum(x.bit_count() for x in graph)
        if total > 10*k:
            return False
        if k >= 2:
            # Remove two vertices to test the remaining nine-set.
            degrees = [x.bit_count() for x in graph]
            if any(degrees[i]+degrees[j]-((graph[i] >> j) & 1) < total//2-4*k
                   for i in range(11) if degrees[i] < total//2-4*k
                   for j in range(i+1, 11)):
                return False
        if not k:
            return True
        # A full-degree vertex must participate in the next matching.
        def matching(mask):
            if not mask:
                return solve(k-1)
            i = min((j for j in range(11) if mask >> j & 1),
                    key=lambda j: (graph[j].bit_count() < k,
                                   (graph[j] & mask).bit_count()))
            rest = mask ^ (1 << i)
            choices = graph[i] & rest
            while choices:
                bit = choices & -choices
                choices ^= bit
                j = bit.bit_length()-1
                graph[i] ^= bit
                graph[j] ^= 1 << i
                if matching(rest ^ bit):
                    colors[min(i,j), max(i,j)] = k-1
                    return True
                graph[i] ^= bit
                graph[j] ^= 1 << i
            return total < 10*k and graph[i].bit_count() < k and matching(rest)
        if total == 10*k:
            # Each color misses one vertex. Permute a color missing
            # the least-degree vertex to the front.
            v = min(range(11), key=lambda j: graph[j].bit_count())
            return matching(2047 ^ (1 << v))
        return matching(2047)
    assert solve(d)
    return tuple(colors[e] for e in edges)


def check(graphs, d):
    count = 0
    for edges in graphs:
        if d == 8:
            # Only nine-sets can exceed the proper odd-set bound.
            deg = [0]*11
            for a, b in edges:
                deg[a] += 1
                deg[b] += 1
            if any(len(edges)-deg[i]-deg[j]+((i,j) in edges) > 32
                   for i, j in combinations(range(11), 2)):
                continue
        colors = factor(edges, d)
        assert colors is not None and verify_coloring(11, edges, d, colors)
        count += 1
    return count


def tight_nines():
    complete = tuple(combinations(range(9), 2))
    for missing in combinations(complete, 4):
        degrees = [0]*9
        for i, j in missing:
            degrees[i] += 1
            degrees[j] += 1
        if degrees == sorted(degrees, reverse=True):
            yield tuple(edge for edge in complete if edge not in missing)


if __name__ == "__main__":
    print("tight nine", check(tight_nines(), 8), flush=True)
    for d in (10, 9, 8):
        print(d, check(tight_complements(d), d), flush=True)
        print(d, check(slack(d), d), flush=True)
