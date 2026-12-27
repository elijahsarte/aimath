"""Cyclic exterior coloring in the tight cut case d=2t-1."""
from itertools import combinations


def certificate(t):
    assert t >= 4
    d = 2*t-1
    vertices = [*range(t-1), t]
    missing = {v: set() for v in vertices}
    for v in range(1, t-1):
        missing[v].add(v-1)
    for v in range(t-2):
        missing[v].add(v+t+1)
    missing[1].remove(0)
    missing[1].add(t)
    missing[t-2].add(0)
    missing[t].update((t-2, t-1))
    assert len(missing[0]) == 1
    assert all(len(missing[v]) == 2 for v in vertices[1:])
    assert set.union(*missing.values()) == set(range(d))
    used = {v: missing[v].copy() for v in vertices}
    for i, j in combinations(vertices, 2):
        color = (i+j) % d
        assert color not in used[i] and color not in used[j]
        used[i].add(color)
        used[j].add(color)
    return missing


if __name__ == "__main__":
    for t in range(4, 201):
        certificate(t)
    print("197 cyclic exterior checks passed")
