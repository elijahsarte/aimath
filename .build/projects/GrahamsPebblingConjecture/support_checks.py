"""Exact connectivity certificates for dense placements on the minimal Lemke products."""

import json
import time
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path

from finite_checks import LEMKE, adjacency
from verify_python import Cache, HERE


FACTOR_ORDER = 8
ORDER = FACTOR_ORDER ** 2
MAX_DELETIONS = 5
SITES = tuple(1 << i for i in range(ORDER))
ALL_SITES = (1 << ORDER) - 1
PAIRS = tuple(combinations_with_replacement(range(len(LEMKE)), 2))
ROWS = tuple(sum(SITES[8 * i + j] for j in range(8)) for i in range(8))
COLUMNS = tuple(sum(SITES[8 * i + j] for i in range(8)) for j in range(8))
COORDINATES = tuple((1 << (i // 8 + 8)) | (1 << (i % 8)) for i in range(ORDER))


def flood(seed, allowed, neighbors):
    seen = 0
    while seed:
        vertex = seed & -seed
        seed ^= vertex
        seen |= vertex
        seed |= neighbors[vertex] & allowed & ~seen
    return seen


def connected(allowed, neighbors):
    return flood(allowed & -allowed, allowed, neighbors) == allowed


def covered_neighborhoods(rows, fibers):
    closed = tuple((1 << i) | sum(1 << j for j in nbrs) for i, nbrs in enumerate(rows))
    return tuple(sum(fibers[i] for i, neighborhood in enumerate(closed)
                     if neighborhood & mask == neighborhood) for mask in range(256))


def boundary_relay(deleted, isolated, neighbors):
    giant = ALL_SITES ^ (deleted | isolated)
    for z in SITES:
        if z & deleted & neighbors[isolated] == 0:
            continue
        joined = giant | z
        if all(connected(joined ^ v, neighbors) for v in SITES if v & joined):
            return z.bit_length() - 1
    raise ValueError(("No common endpoint for disjoint paths", deleted, isolated))


def verify_product(left_edges, right_edges):
    left, right = (adjacency(8, ((a - 1, b - 1) for a, b in edges))
                   for edges in (left_edges, right_edges))
    for rows in (left, right):
        base_neighbors = {1 << i: sum(1 << j for j in row) for i, row in enumerate(rows)}
        if not connected(255, base_neighbors):
            raise ValueError("The intact row and column argument needs connected factors")
    product = tuple(sum(SITES[8 * x + j] for x in left[i])
                    + sum(SITES[8 * i + y] for y in right[j])
                    for i in range(8) for j in range(8))
    neighbors = dict(zip(SITES, product, strict=True))
    eligible_rows = covered_neighborhoods(left, ROWS)
    eligible_columns = covered_neighborhoods(right, COLUMNS)
    candidates = tuple(a & b for a in eligible_rows for b in eligible_columns)
    expected = {}
    for vertex, mask in neighbors.items():
        if mask.bit_count() == 4:
            cuts = (mask, *(mask | spare for spare in SITES if spare & (mask | vertex) == 0))
        elif mask.bit_count() == MAX_DELETIONS:
            cuts = (mask,)
        else:
            continue
        for cut in cuts:
            if cut in expected:
                raise ValueError("Multiple isolated vertices share a cut")
            expected[cut] = vertex

    checked = []
    separators = []
    for size in range(MAX_DELETIONS + 1):
        count = 0
        for deleted in combinations(range(ORDER), size):
            mask = 0
            touched = 0
            for v in deleted:
                mask |= SITES[v]
                touched |= COORDINATES[v]
            # The intact rows and columns form one connected core. Any survivor
            # outside the candidate box already lies in, or has an edge to, that core.
            pending = candidates[touched] & ~mask
            while pending:
                before = pending
                trial = pending
                while trial:
                    v = trial & -trial
                    trial ^= v
                    if neighbors[v] & ~(pending | mask):
                        pending ^= v
                if pending == before:
                    break
            isolated = expected.get(mask, 0)
            if pending != isolated:
                raise ValueError(("Unexpected component outside the intact fibers", deleted, pending))
            if isolated:
                relay = boundary_relay(mask, isolated, neighbors)
                separators.append((deleted, isolated.bit_length() - 1, relay))
            count += 1
        checked.append(count)
    return {"deletions": checked, "separators": separators}


def validate_product(result):
    if result["deletions"] != [comb(ORDER, k) for k in range(MAX_DELETIONS + 1)]:
        raise ValueError("Deletion counts do not give full coverage")
    cuts = result["separators"]
    if len({removed for removed, _, _ in cuts}) != len(cuts):
        raise ValueError("Repeated separator")
    for removed, isolated, relay in cuts:
        if (len(removed) not in (4, 5) or tuple(sorted(set(removed))) != removed
                or isolated in removed or relay not in removed):
            raise ValueError("Malformed neighborhood separator")
        if not all(0 <= v < ORDER for v in (*removed, isolated)):
            raise ValueError("Invalid vertex in separator certificate")
    return True


def verify_support():
    start = time.monotonic()
    cache = Cache()
    dependencies = {"product reachability and cut checker": Path(__file__).resolve(),
                    "factor graphs": HERE / "finite_checks.py"}
    options = {"files": dependencies, "complete": True, "assumptions": [],
               "configuration": {"max deletions": MAX_DELETIONS, "product order": ORDER}}

    def compute():
        results = []
        for i, j in PAIRS:
            def check():
                return verify_product(LEMKE[i], LEMKE[j])

            results.append(cache.verify("certificate", f"pebbling/lemke-product-support/{i}/{j}",
                                        (LEMKE[i], LEMKE[j]), check, validate=validate_product,
                                        **options))
        return results

    def validate(results):
        if len(results) != len(PAIRS):
            raise ValueError("Product coverage incomplete")
        return all(validate_product(result) for result in results)

    results = cache.verify("checker", "pebbling/lemke-product-support", LEMKE, compute,
                           validate=validate, **options)
    for (i, j), result in zip(PAIRS, results, strict=True):
        print(f"L{i} x L{j} checked {sum(result['deletions'])} deletion sets, "
              f"with {len(result['separators'])} separators of size four or five.")
    stats = cache.stats(cache.run)
    print("Dense support certificates passed in %.2fs. " % (time.monotonic() - start)
          + json.dumps({key: stats[key] for key in ("hits", "misses", "newly_validated", "reused",
                                                    "invalidated", "saved_seconds")}, sort_keys=True))
    return results


if __name__ == "__main__":
    verify_support()
