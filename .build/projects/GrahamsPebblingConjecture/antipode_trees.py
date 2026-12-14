"""Legal geodesic purchase trees on the original Lemke square."""
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from height_cuts import distances, square
from square_paths import square_action

HERE = Path(__file__).resolve().parent


def instance(root, gap, support):
    graph = square(0, 0)
    depth = distances(graph, root)
    apex, = [v for v in depth if depth[v] == 6]
    outward = distances(graph, apex)
    if not 1 <= gap <= 64 or not 1 <= support <= 62:
        raise ValueError("Parameter range")
    if any(depth[v]+outward[v] != 6 for v in depth):
        raise ValueError("Not a full interval")
    order = sorted((v for v in depth if v not in (root, apex)), key=depth.get, reverse=True)
    if len(order) != 62:
        raise ValueError("Vertex coverage")
    rng = Random(187)
    trees = []
    for _ in range(500):
        p = [rng.choice([u for u in graph[v] if depth[u] < depth[v]])
             if v not in (root, apex) else -1 for v in range(64)]
        if any(p[v] not in graph[v] or depth[p[v]]+1 != depth[v] for v in order):
            raise ValueError("Parent edge")
        trees.append(p)
    symmetry = []
    for p in square_action()[2]:
        if p[root] != root or p == tuple(range(64)):
            continue
        if (sorted(p) != list(range(64)) or p[apex] != apex or
                any(p[u] not in graph[p[v]] for v in depth for u in graph[v])):
            raise ValueError("Invalid permutation")
        symmetry.append(p)
    rows = [[root, gap, support, len(trees), len(symmetry)],
            [depth[i] for i in range(64)], order, *trees, *symmetry]
    return '\n'.join(' '.join(map(str, row)) for row in rows)+'\n'


def build(binary):
    run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
         str(HERE / "antipode_trees.cpp"), "-o", str(binary)], check=True)


def verify(binary, root, gap, support):
    result = run([str(binary)], text=True, input=instance(root, gap, support),
                 capture_output=True, check=True)
    lines = result.stdout.splitlines()
    label, *counts = lines[-1].split()
    if label != "total" or len(counts) != 4:
        raise ValueError("Census incomplete")
    visits, trials, leaves, failures = map(int, counts)
    print(root, gap, support, visits, trials, leaves, failures, flush=True)
    if failures or len(lines) != 1:
        raise ValueError(("Unresolved", lines[:3]))
    return visits, trials, leaves


def verify_antipodes():
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "trees"
        build(binary)
        if verify(binary, 9, 22, 13) != (4192720, 11795435, 67788):
            raise ValueError("Unexpected search coverage")


if __name__ == "__main__":
    verify_antipodes()
