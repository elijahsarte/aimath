"""Exhaustively cover size-six separators in the minimal Lemke products."""

import json
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

from finite_checks import LEMKE, adjacency
from support_checks import ALL_SITES, COLUMNS, PAIRS, ROWS, SITES, covered_neighborhoods, flood
from verify_python import Cache, HERE


CUT_SIZE = 6
COMPONENT_SIZES = ((1, 57), (2, 56), (1, 1, 56))


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def maximal_boxes(rows, fibers):
    admissible = {eligible for touched, eligible in enumerate(covered_neighborhoods(rows, fibers))
                  if touched.bit_count() <= CUT_SIZE and eligible}
    return tuple(sorted(mask for mask in admissible
                        if not any(other != mask and other & mask == mask for other in admissible)))


def separating_sets(left, right, neighbors):
    """Any component off the intact-fiber core lies in one of these boxes."""
    considered = set()
    boundaries = []
    for rows in maximal_boxes(left, ROWS):
        for columns in maximal_boxes(right, COLUMNS):
            box = rows & columns
            cluster = box
            while cluster:
                if cluster not in considered:
                    considered.add(cluster)
                    boundary = 0
                    for vertex in sites(cluster):
                        boundary |= neighbors[vertex]
                    boundary &= ~cluster
                    if (boundary.bit_count() <= CUT_SIZE
                            and flood(cluster & -cluster, cluster, neighbors) == cluster):
                        boundaries.append((cluster, boundary))
                cluster = (cluster - 1) & box
    cuts = set()
    for cluster, boundary in boundaries:
        remaining = CUT_SIZE - boundary.bit_count()
        available = ALL_SITES ^ (cluster | boundary)
        cuts.update(boundary | sum(extra) for extra in combinations(sites(available), remaining))
    return cuts, len(considered), len(boundaries)


def biconnected(allowed, neighbors):
    """In undirected DFS, identify cut vertices from the lowest reachable ancestor."""
    entry = {}

    def visit(vertex, parent):
        entry[vertex] = low = len(entry)
        children = 0
        for other in sites(neighbors[vertex] & allowed & ~parent):
            if other in entry:
                low = min(low, entry[other])
                continue
            children += 1
            reached = visit(other, vertex)
            if reached < 0 or (parent and reached >= entry[vertex]) or (not parent and children > 1):
                return -1
            low = min(low, reached)
        return low

    return visit(allowed & -allowed, 0) >= 0 and len(entry) == allowed.bit_count()


def find_entry(component, cut, giant, neighbors):
    boundary = 0
    for vertex in sites(component):
        boundary |= neighbors[vertex]
    relays = tuple(sites(boundary & cut))
    for relay in relays:
        if biconnected(giant | relay, neighbors):
            return 0
    for omitted in sites(giant):
        for relay in relays:
            if biconnected((giant ^ omitted) | relay, neighbors):
                return omitted
    raise ValueError(("No 2-connected entry after at most one omission", cut, component))


def verify_product_six(left_edges, right_edges):
    left, right = (adjacency(8, ((a - 1, b - 1) for a, b in edges))
                   for edges in (left_edges, right_edges))
    for rows in (left, right):
        base = {1 << i: sum(1 << j for j in row) for i, row in enumerate(rows)}
        if flood(1, 255, base) != 255:
            raise ValueError("Disconnected factor")
    neighbors = {SITES[8 * i + j]: sum(SITES[8 * x + j] for x in left[i])
                 + sum(SITES[8 * i + y] for y in right[j])
                 for i in range(8) for j in range(8)}
    cuts, considered, cluster_count = separating_sets(left, right, neighbors)
    signatures = Counter()
    relay_tests = 0
    omissions = 0
    for cut in sorted(cuts):
        survivors = ALL_SITES ^ cut
        components = []
        while survivors:
            component = flood(survivors & -survivors, survivors, neighbors)
            components.append(component)
            survivors ^= component
        components.sort(key=int.bit_count)
        *small, giant = components
        shape = tuple(c.bit_count() for c in components)
        if shape not in COMPONENT_SIZES:
            raise ValueError(("Unhandled component sizes", cut, shape))
        signatures[shape] += 1
        for component in small:
            omissions += int(bool(find_entry(component, cut, giant, neighbors)))
            relay_tests += 1
        if len(small) == 2 and not (neighbors[small[0]] & neighbors[small[1]] & cut):
            raise ValueError(("The two isolated vertices have no common neighbor", cut))
    return {"subsets": considered, "clusters": cluster_count,
            "cut_shapes": tuple(signatures[shape] for shape in COMPONENT_SIZES),
            "cut_count": len(cuts), "relay_tests": relay_tests, "omissions": omissions}


def validate_product(result):
    counts = result["cut_shapes"]
    if len(counts) != len(COMPONENT_SIZES) or any(t < 0 for t in counts):
        raise ValueError("Invalid component counts")
    if not 0 < result["clusters"] <= result["subsets"] or sum(counts) != result["cut_count"]:
        raise ValueError("Incomplete separator coverage")
    if sum(counts) + counts[-1] != result["relay_tests"]:
        raise ValueError("Incomplete relay coverage")
    if not 0 <= result["omissions"] <= result["relay_tests"]:
        raise ValueError("Invalid count of omitted vertices")
    return True


def verify_six_cuts():
    start = time.monotonic()
    cache = Cache()
    options = {
        "files": {"six-vertex cut enumeration": Path(__file__).resolve(),
                  "intact-fiber operations": HERE / "support_checks.py",
                  "minimal Lemke factors": HERE / "finite_checks.py"},
        "complete": True, "assumptions": [], "configuration": {"cut size": CUT_SIZE},
    }

    def compute():
        results = []
        for i, j in PAIRS:
            def check():
                return verify_product_six(LEMKE[i], LEMKE[j])

            results.append(cache.verify("certificate", f"pebbling/lemke-product-six-cuts/{i}/{j}",
                                        (LEMKE[i], LEMKE[j]), check, validate=validate_product,
                                        **options))
        return results

    def validate(results):
        return len(results) == len(PAIRS) and all(validate_product(result) for result in results)

    results = cache.verify("checker", "pebbling/lemke-product-six-cuts", LEMKE, compute,
                           validate=validate, **options)
    for (i, j), result in zip(PAIRS, results, strict=True):
        print(f"L{i} x L{j} size-six separators {result['cut_shapes']}, "
              f"with {result['relay_tests']} relay checks and {result['omissions']} omissions. "
              f"Enumerated {result['subsets']} distinct off-core subsets.")
    stats = cache.stats(cache.run)
    print("Six-cut certificates passed in %.2fs. " % (time.monotonic() - start)
          + json.dumps({key: stats[key] for key in ("hits", "misses", "newly_validated", "reused",
                                                    "invalidated", "saved_seconds")}, sort_keys=True))
    return results


if __name__ == "__main__":
    verify_six_cuts()
