"""Use coordinate and twin symmetries to cover size-nine cuts of the original square."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE
from six_cut_checks import biconnected, sites
from square_cut_search import (image, off_core_components, remaining_components, square_geometry,
                               square_symmetries, usable_relays)
from support_checks import ALL_SITES, COLUMNS, ROWS
from verify_python import Cache, HERE


CUT_SIZE = 9
SHAPES = ((1,), (1, 1), (2,), (3,), (1, 2), (1, 1, 1), (4,))


def equal_line_predecessors(factor, component, boundary):
    groups = {}
    previous = []
    for i, fiber in enumerate(ROWS):
        key = (factor[i], (component & fiber) >> (8 * i), (boundary & fiber) >> (8 * i))
        previous.append(groups.get(key))
        groups[key] = i
    return previous


def transpose_mask(mask):
    return sum(1 << (8 * (v % 8) + v // 8) for v in (b.bit_length() - 1 for b in sites(mask)))


def ordered_extensions(factor, component, boundary, cut_size=None):
    """Each extra deletion set has an orbit member ordered on both sets of twins."""
    row_before = equal_line_predecessors(factor, component, boundary)
    column_before = equal_line_predecessors(factor, transpose_mask(component), transpose_mask(boundary))
    ordered_columns = tuple((j, k) for j, k in enumerate(column_before) if k is not None)
    unused = ALL_SITES ^ (component | boundary)
    extra = (CUT_SIZE if cut_size is None else cut_size) - boundary.bit_count()
    row_masks = []
    for i, row in enumerate(ROWS):
        open_sites = tuple(v >> (8 * i) for v in sites(unused & row))
        row_masks.append(tuple(tuple(sorted(sum(values) for values in combinations(open_sites, size)))
                               for size in range(extra + 1)))
    prior_masks = [0] * 8

    def visit(i, left, total):
        if i == 8:
            if left == 0 and all((total & COLUMNS[j]) >> j >= (total & COLUMNS[k]) >> k
                                 for j, k in ordered_columns):
                yield total
            return
        predecessor = row_before[i]
        minimum = prior_masks[predecessor] if predecessor is not None else 0
        for count in range(left + 1):
            for mask in row_masks[i][count]:
                if mask >= minimum:
                    prior_masks[i] = mask
                    yield from visit(i + 1, left - count, total | (mask << (8 * i)))

    yield from visit(0, extra, 0)


def component_representatives(boundaries, symmetries):
    used = set()
    for component, boundary in sorted(boundaries.items(),
                                      key=lambda pair: (-pair[1].bit_count(), pair[0])):
        if component in used:
            continue
        for symmetry in symmetries:
            moved = image(component, symmetry)
            if boundaries.get(moved) != image(boundary, symmetry):
                raise ValueError("Incorrect component orbit")
            used.add(moved)
        yield component, boundary


def core_omissions(neighbors, large, relays):
    if any(biconnected(large | relay, neighbors) for relay in relays):
        return 0
    for n in (1, 2):
        for outside in combinations(sites(large), n):
            core = large ^ sum(outside)
            if all(neighbors[v] & core for v in outside) and any(
                    biconnected(core | relay, neighbors) for relay in relays):
                return n
    raise ValueError("No relay with at most two directly attached omissions")


def verify_template(factor, neighbors, component, boundary):
    shapes = Counter()
    omissions = Counter()
    isolated_routes = 0
    for extra in ordered_extensions(factor, component, boundary):
        cut = boundary | extra
        *small, large = remaining_components(neighbors, cut)
        shape = tuple(v.bit_count() for v in small)
        if shape not in SHAPES or component not in small:
            raise ValueError(("Unexpected fringe", cut, shape))
        shapes[shape] += 1
        for part in small:
            relays = usable_relays(neighbors, cut, part, large)
            border = 0
            for v in sites(part):
                border |= neighbors[v] & cut
            disjoint = []
            for other in small:
                if part == other:
                    continue
                other_border = 0
                for v in sites(other):
                    other_border |= neighbors[v] & cut
                if not border & other_border:
                    disjoint.append(other)
            if disjoint:
                if shape != (1, 1) or len(disjoint) != 1:
                    raise ValueError(("Detached components lack a common relay", cut, part))
                source = disjoint[0]
                if (not any((neighbors[z] & large).bit_count() >= 2
                            for z in sites(neighbors[source] & cut))
                        or not any(biconnected(large | z, neighbors) for z in relays)):
                    raise ValueError(("Separated singleton cannot feed two sources", cut, part, source))
                isolated_routes += 1
                omissions[0] += 1
            else:
                try:
                    omissions[core_omissions(neighbors, large, relays)] += 1
                except ValueError as problem:
                    raise ValueError(("Unverified large-component relay", cut, part)) from problem
    return {"counts": tuple(shapes[shape] for shape in SHAPES),
            "omissions": tuple(omissions[n] for n in range(3)), "isolated_routes": isolated_routes}


def valid_template(result):
    if len(result["counts"]) != len(SHAPES) or len(result["omissions"]) != 3:
        raise ValueError("Incomplete certificate counts")
    if sum(result["omissions"]) != sum(n * len(s) for n, s in zip(result["counts"], SHAPES, strict=True)):
        raise ValueError("Incomplete relay checks")
    if not 0 <= result["isolated_routes"] <= result["omissions"][0]:
        raise ValueError("Invalid count of isolated-source routes")
    return True


def verify_square_nine():
    start = monotonic()
    cache = Cache()
    factor, neighbors = square_geometry()
    boundaries, _ = off_core_components(neighbors, CUT_SIZE)
    reps = tuple(component_representatives(boundaries, square_symmetries(factor)))
    settings = {
        "files": {"ordered extension verifier": Path(__file__).resolve(),
                  "light-line coverage": HERE / "square_cut_search.py",
                  "factor graph": HERE / "finite_checks.py",
                  "component and cut vertex tests": HERE / "six_cut_checks.py",
                  "deleted-site geometry": HERE / "support_checks.py"},
        "assumptions": [], "configuration": {"deletions": CUT_SIZE}, "complete": True,
    }

    def compute():
        results = []
        for i, (component, boundary) in enumerate(reps, 1):
            def check():
                return verify_template(factor, neighbors, component, boundary)

            result = cache.verify("certificate", f"pebbling/square-nine/{component:x}",
                                  {"graph": LEMKE[0], "component": component, "boundary": boundary},
                                  check, validate=valid_template, **settings)
            results.append(result)
            print(f"Nine-cut component {i}/{len(reps)}. "
                  f"{sum(result['counts'])} cuts, relay omissions {result['omissions']}, "
                  f"{monotonic() - start:.2f}s elapsed.", flush=True)
        return results

    def validate(results):
        return len(results) == len(reps) and all(valid_template(row) for row in results)

    results = cache.verify("checker", "pebbling/original-square-nine-cuts",
                           {"edges": LEMKE[0], "components": reps}, compute, validate=validate, **settings)
    print(f"Size-nine cut coverage {tuple(sum(row['counts'][i] for row in results) for i in range(len(SHAPES)))}. "
          f"Verification took {monotonic() - start:.2f}s.")
    return results


if __name__ == "__main__":
    verify_square_nine()
