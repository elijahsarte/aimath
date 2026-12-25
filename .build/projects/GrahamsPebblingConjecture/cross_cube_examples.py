"""OpenAI Codex. Two cliques with a cyclic bipartite interface."""
from itertools import product


def check(parts):
    n = sum(parts)
    vertices = set(product(range(2), range(n+1)))
    adj = {(s, i): {(s, j) for j in range(n+1) if i != j} for s, i in vertices}
    if n >= 5:
        for s in range(2):
            adj[s, 1].remove((s, 2))
            adj[s, 2].remove((s, 1))
    start = 1
    for k in parts:
        assert k >= 2
        for i in range(k):
            for j in (i, (i+1) % k):
                x, y = (0, start+i), (1, start+j)
                adj[x].add(y)
                adj[y].add(x)
        start += k
    special = set()
    for t in vertices:
        bad = {i for i in vertices-adj[t]-{t} if len(adj[i] & adj[t]) < 2}
        if not bad:
            continue
        s, idx = t
        z = (1-s, 0)
        assert idx == 0 and bad == {z} and not adj[t] & adj[z]
        special.add(t)
        a, b = adj[t], adj[z]
        assert vertices == a | b | {t, z} and len(b) >= 2
        assert all(len(adj[x] & a) >= 2 for x in b)
        assert all(adj[x] & b for x in a)
        if parts[0] == 3:
            core = {(side, i) for side in range(2) for i in range(4)}
            # t and B on the left, z and A on the right.
            left, right = ({t} | (core & b)), ({z} | (core & a))
            missing = [right-adj[x] for x in left]
            assert all(len(m) == 1 for m in missing) and set.union(*missing) == right
            assert all((adj[x] & a)-core for x in b-core)
    assert len(special) == 2
    return len(vertices)


if __name__ == '__main__':
    sizes = [check((k,)) for k in range(3, 25)]
    partners = [check((3, k)) for k in range(2, 25)]
    print(len(sizes)*len(partners), min(sizes)*min(partners), max(sizes)*max(partners))
