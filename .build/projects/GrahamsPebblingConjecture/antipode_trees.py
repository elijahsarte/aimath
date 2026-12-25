"""Legal geodesic purchase trees on the original Lemke square."""
import json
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


def replay_residuals(lines, root, gap, support, plans):
    graph = square(0, 0)
    apex, = [v for v, d in distances(graph, root).items() if d == 6]
    seen = set()
    for line in lines:
        label, raw = line.split()
        mask = int(raw)
        if (label != "residual" or raw in seen or not 0 < mask < 2**64
                or mask.bit_count() != support or mask & ((1 << root) | (1 << apex))):
            raise ValueError("Invalid residual")
        seen.add(raw)
        stock = [(mask >> v) & 1 for v in range(64)]
        stock[apex] = 64-gap
        for move in plans[raw]:
            if type(move) is not int or not 0 <= move < 4096:
                raise ValueError("Invalid move encoding")
            u, v = divmod(move, 64)
            if v not in graph[u] or stock[u] < 2:
                raise ValueError(("Illegal move", raw, u, v))
            stock[u] -= 2
            stock[v] += 1
        if not stock[root]:
            raise ValueError(("Target missed", raw))
    if seen != set(plans):
        raise ValueError("Residual coverage")


def check_output(output, root, gap, support):
    lines = output.splitlines()
    label, *counts = lines[-1].split()
    if label != "total" or len(counts) != 4:
        raise ValueError("Census incomplete")
    visits, trials, leaves, failures = map(int, counts)
    if failures != len(lines)-1 or (visits, trials, leaves, failures) != EXPECTED[root, gap]:
        raise ValueError(("Unexpected search coverage", root, gap, counts))
    plans = json.loads((HERE / "antipode_plans.json").read_text(encoding="utf-8"))
    replay_residuals(lines[:-1], root, gap, support, plans.get(f"{root}/{gap}", {}))
    print(root, gap, support, visits, trials, leaves, failures, flush=True)


EXPECTED = {
    (9, 24): (11013608, 25654451, 657105, 271),
    (12, 24): (4730151, 10346971, 54874, 15),
    (36, 26): (13459671, 46344101, 91329, 23),
}


def verify_antipodes():
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "trees"
        build(binary)
        for root, gap in EXPECTED:
            result = run([str(binary)], text=True, input=instance(root, gap, 13),
                         capture_output=True, check=True)
            check_output(result.stdout, root, gap, 13)


if __name__ == "__main__":
    verify_antipodes()


def antipode_declarations():
    """Batch identical moves in a topological order of their directed edges."""
    from collections import Counter
    from graphlib import TopologicalSorter
    plans = json.loads((HERE / "antipode_plans.json").read_text(encoding="utf-8"))
    checks = []
    graph = square(0, 0)
    for key, routes in plans.items():
        root, gap = map(int, key.split("/"))
        depth = distances(graph, root)
        apex, = [v for v in depth if depth[v] == 6]
        if EXPECTED[root, gap][3] != len(routes):
            raise ValueError("Missing plans")
        for raw, moves in routes.items():
            stock = [(apex, 64-gap)] + [(v, 1) for v in range(64) if int(raw) >> v & 1]
            dependencies = TopologicalSorter()
            for code in moves:
                dependencies.add(code % 64, code // 64)
            rank = {v: i for i, v in enumerate(dependencies.static_order())}
            batches = [(code // 64, code % 64, count) for code, count in
                       sorted(Counter(moves).items(), key=lambda p: rank[p[0] // 64])]
            checks.append(f"example : Pebbling.lemkePlanAccepts {root} {stock} {batches} = true := by decide")
    if len(checks) != sum(counts[3] for counts in EXPECTED.values()):
        raise ValueError("Incomplete batch coverage")
    return "\n".join(checks)+"\n", len(checks)
