"""Exact classification of the tight nine-vertex branch configuration.

Fix a degree-three vertex i with distinct neighbors j,k,y and their
unique other neighbors p,q,r.  Every remaining edge must avoid triangles
and pentagons with the forced tree, leaving 19 optional edges.  Enumerate
all subsets with degree, triangle, pentagon, bipartiteness and
neighborhood-antichain checks.  The six survivors are the labeled copies
of the theta graph with path lengths 3,3,4.
"""

from itertools import combinations

N = 9
I, J, K, Y, P, Q, R, S, T = range(N)
FIXED = [(I, J), (I, K), (I, Y), (J, P), (K, Q), (Y, R)]
# Each edge below avoids a triangle or pentagon together with FIXED.
# Recompute the exact optional edges from first principles.
def creates_short_cycle(adj, a, b):
    if adj[a] & adj[b]:
        return True

    def path(u, target, length, seen):
        if length == 0:
            return u == target
        for v in range(N):
            if adj[u] >> v & 1 and not (seen >> v & 1):
                if path(v, target, length - 1, seen | 1 << v):
                    return True
        return False

    return path(b, a, 4, 1 << b)

def build_optional():
    fixed = [0] * N
    for a, b in FIXED:
        fixed[a] |= 1 << b
        fixed[b] |= 1 << a
    result = []
    for a, b in combinations(range(N), 2):
        # A fourth neighbor at I would force cover.size >= 11.
        if fixed[a] >> b & 1 or a == I or b == I:
            continue
        if not creates_short_cycle(fixed, a, b):
            result.append((a, b))
    return result

def nonbipartite(adj):
    colors = [-1] * N
    colors[I] = 0
    stack = [I]
    conflict = False
    while stack:
        u = stack.pop()
        for v in range(N):
            if adj[u] >> v & 1:
                if colors[v] < 0:
                    colors[v] = colors[u] ^ 1
                    stack.append(v)
                elif colors[v] == colors[u]:
                    conflict = True
    return conflict and all(c >= 0 for c in colors)

def antichain(adj):
    for u in range(N):
        for v in range(u + 1, N):
            if adj[u] & ~adj[v] == 0 or adj[v] & ~adj[u] == 0:
                return False
    return True

def classify():
    optional = build_optional()
    assert len(optional) == 19
    deg_remaining = [[0] * N for _ in range(len(optional) + 1)]
    for idx in range(len(optional) - 1, -1, -1):
        deg_remaining[idx] = deg_remaining[idx + 1][:]
        a, b = optional[idx]
        deg_remaining[idx][a] += 1
        deg_remaining[idx][b] += 1

    adj = [0] * N
    deg = [0] * N
    for a, b in FIXED:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
        deg[a] += 1
        deg[b] += 1

    survivors = []

    def search(idx):
        if any(deg[v] + deg_remaining[idx][v] < 2 for v in range(N)):
            return
        if any(deg[v] > 3 for v in range(N)):
            return
        if idx == len(optional):
            if any(d < 2 or d > 3 for d in deg) or deg[I] != 3:
                return
            if nonbipartite(adj) and antichain(adj):
                survivors.append(tuple(
                    (a, b) for a, b in combinations(range(N), 2)
                    if adj[a] >> b & 1))
            return
        a, b = optional[idx]
        search(idx + 1)
        if deg[a] < 3 and deg[b] < 3 and not creates_short_cycle(adj, a, b):
            adj[a] |= 1 << b
            adj[b] |= 1 << a
            deg[a] += 1
            deg[b] += 1
            search(idx + 1)
            deg[a] -= 1
            deg[b] -= 1
            adj[a] &= ~(1 << b)
            adj[b] &= ~(1 << a)

    search(0)
    return survivors

def theta_shape(edges):
    """Recognize two degree-three branch vertices joined by paths 3,3,4."""
    adj = [set() for _ in range(N)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    branches = [v for v in range(N) if len(adj[v]) == 3]
    if len(branches) != 2 or any(len(adj[v]) not in (2, 3) for v in range(N)):
        return False
    u, v = branches
    # Walk each of the three paths from u to v.
    lengths = []
    for start in adj[u]:
        prev, cur, length = u, start, 1
        while cur != v:
            nxt = [w for w in adj[cur] if w != prev]
            if len(nxt) != 1:
                return False
            prev, cur = cur, nxt[0]
            length += 1
        lengths.append(length)
    return sorted(lengths) == [3, 3, 4] and all(
        len(adj[x]) == 2 for x in range(N) if x not in branches)

def check():
    survivors = classify()
    assert len(survivors) == 6
    assert all(theta_shape(edges) for edges in survivors)
    # The theorem's local conclusion: j,k,y have degree exactly two and
    # their other neighbors p,q,r are distinct.
    for edges in survivors:
        adj = [set() for _ in range(N)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        assert [len(adj[x]) for x in (J, K, Y)] == [2, 2, 2]
        assert all(len(adj[x]) >= 2 for x in range(N))
        # The three other neighbors p,q,r are pairwise nonadjacent.
        assert Q not in adj[P] and R not in adj[P] and R not in adj[Q]
        # Their only possible neighbors are their fixed partner or S,T.
        assert adj[P] - {J} <= {S, T}
        assert adj[Q] - {K} <= {S, T}
        assert adj[R] - {Y} <= {S, T}
        assert ({S, T} & adj[P]) and ({S, T} & adj[Q]) and ({S, T} & adj[R])
        # An outer tip cannot have both remaining vertices as neighbors.
        assert len({S, T} & adj[P]) == 1
        assert len({S, T} & adj[Q]) == 1
        assert len({S, T} & adj[R]) == 1
        # Two of p,q,r share an outside neighbor (pigeonhole on S,T).
        common = [pair for pair in ((P, Q), (P, R), (Q, R))
                  if ({S, T} & adj[pair[0]]) & ({S, T} & adj[pair[1]])]
        assert len(common) == 1
        # The common outside neighbor is not adjacent to the center I.
        shared = ({S, T} & adj[common[0][0]] & adj[common[0][1]])
        assert not ({I, J, K, Y} & shared)
        # No outside vertex touches all three outer tips.
        assert not ({S, T} & adj[P] & adj[Q] & adj[R])
        outer = [next(iter({S, T} & adj[x])) for x in (P, Q, R)]
        assert len(set(outer)) == 2
        common_pair = common[0]
        third = next(x for x in (P, Q, R) if x not in common_pair)
        z = next(iter(shared))
        w = next(iter({S, T} & adj[third]))
        assert w in adj[z]
        assert adj[z] == {common_pair[0], common_pair[1], w}
        assert adj[w] == {third, z}
        assert all(len(adj[x]) == 2 for x in (P, Q, R))
        # Every survivor has exactly two degree-three branch vertices.
        assert sorted(len(a) for a in adj) == [2] * 7 + [3] * 2
        # The two branch vertices split p,q,r as a two-one attachment.
        branches = [x for x in range(N) if len(adj[x]) == 3]
        assert I in branches
        other = next(x for x in branches if x != I)
        assert other == z
        assert sum(1 for x in (P, Q, R) if other in adj[x]) == 2
    print(len(survivors), "labeled theta(3,3,4) completions")

if __name__ == "__main__":
    check()
