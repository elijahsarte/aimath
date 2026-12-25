"""OpenAI Codex. Screen a four-hole order-ten factor extension."""

from itertools import combinations
from itertools import product

from two_hole_ten_certificate import BASE_ADJ, FLIP
import corner_ten_local as local


def run():
    # Delete two edges of the K4 induced by vertices 1..4 and the two
    # corresponding edges in the other layer under the factor involution.
    layer_edges = tuple(combinations(range(1, 5), 2))
    cases = 0
    minimum_codegrees = []
    failures = []
    crosslayer_survivors = []
    local_fiber_failures = []
    local_exception_profiles = []
    for removed in combinations(layer_edges, 2):
        deleted = tuple(removed) + tuple(
            tuple(sorted((FLIP[u], FLIP[v]))) for u, v in removed
        )
        adj = [set(row) for row in BASE_ADJ]
        for u, v in deleted:
            adj[u].remove(v)
            adj[v].remove(u)
        assert all({FLIP[v] for v in adj[u]} == adj[FLIP[u]]
                   for u in range(10))

        missing = [(root, v) for root in (*local.NEAR, *local.FAR)
                   for v in range(10) if v != root and v not in adj[root]]
        codegrees = [(len(adj[u] & adj[v]), u, v) for u, v in missing]
        minimum = min(value for value, _, _ in codegrees)
        witness = min((u, v) for value, u, v in codegrees if value == minimum)
        cases += 1
        minimum_codegrees.append(minimum)
        if minimum < 2:
            failures.append((removed, witness, minimum))
            continue

        witnesses = []
        for t, z in ((local.ROOT, local.CORNER),
                     (local.CORNER, local.ROOT)):
            for A in combinations([v for v in range(10) if v not in (t, z)], 4):
                B = tuple(v for v in range(10)
                          if v not in (t, z) and v not in A)
                if (all(a in adj[t] for a in A)
                    and all(b in adj[z] for b in B)
                    and all(A[i] in adj[B[i]] and
                            A[(i + 1) % 4] in adj[B[i]] for i in range(4))
                    and all(b in adj[B[0]] for b in B[1:])):
                    witnesses.append((t, z, A, B))
        if witnesses:
            crosslayer_survivors.append((removed, witnesses[0]))
            local.ADJ[:] = [set(row) for row in adj]
            local.solves.cache_clear()
            local.nonroot_pair.cache_clear()
            try:
                local.check(FLIP)
            except AssertionError as error:
                # All earlier exact local-fiber checks passed; the stored
                # certificate's final exceptional-pair pattern changed.
                assert error.args and error.args[0][0] == 4
                local_fiber_failures.append((removed, error.args[0][0]))
                rows = []
                for mass in range(5, 10):
                    for row in local.allocations(mass, 9):
                        stock = (0, *row)
                        ceiling = sum((x + 1) // 2 for x in row)
                        if ceiling < 5 or local.solves(stock):
                            continue
                        good = set()
                        for x in range(1, 10):
                            added = list(stock)
                            added[x] += 1
                            if local.solves(tuple(added)):
                                good.add(x)
                        rows.append((ceiling, stock, good,
                                     {x for x in range(1, 10) if stock[x]}))
                vertices = set(range(1, 10))
                exceptions = []
                for (a, A, good, _), (b, B, _, support) in product(rows, repeat=2):
                    if a + b < 14 or any(B[x] >= 2 for x in good):
                        continue
                    reach = good & support
                    while reach and ((new := set.union(*(local.ADJ[x] for x in reach))
                                      & support) - reach):
                        reach |= new
                    can = good | reach | (set.union(*(local.ADJ[x] for x in reach))
                                          if reach else set())
                    if not vertices <= can:
                        exceptions.append((A, B, vertices - can))
                assert len(exceptions) == 4
                local_exception_profiles.append((removed, exceptions))
            else:
                raise AssertionError("unexpectedly matched the old fiber certificate")

    assert cases == 15
    assert len(failures) == 4 and len(crosslayer_survivors) == 2
    assert len(local_fiber_failures) == 2
    print("Two-edge-per-layer deletion patterns:", cases)
    print("Minimum codegrees:", sorted(set(minimum_codegrees)))
    print("Codegree failures:", len(failures), failures)
    print("CrossLayers survivors after codegree screen:",
          len(crosslayer_survivors), crosslayer_survivors)
    print("Survivors with changed exact local exceptional-pair count:",
          local_fiber_failures)
    print("Exact local exceptional profiles:", local_exception_profiles)
    return cases, minimum_codegrees, failures, crosslayer_survivors, local_fiber_failures


if __name__ == "__main__":
    run()
