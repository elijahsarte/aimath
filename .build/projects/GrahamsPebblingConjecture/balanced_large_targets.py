"""Check largest-component targets when every factor line has at least two holes."""

import argparse
from itertools import combinations
from math import comb
from os import name as platform
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from balanced_core_cnf import build_formula
from finite_checks import LEMKE
from heavy_box_frontier import fragment_unions
from near_balanced_checks import near_balanced_components, quota_patterns
from square_cut_search import remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, COLUMNS, ROWS
from verify_python import Cache, HERE, SOURCES
from wide_cut_frontier import exact_escape, relay_closures, relay_cover


EXPECTED = {
    18: {"components": 126, "region_orbits": 139, "closures": 163,
         "exact_cuts": 195, "profiles": 0, "clauses": 10699, "proof_steps": 76494},
    19: {"components": 323, "region_orbits": 583, "closures": 706,
         "exact_cuts": 30680, "profiles": 72, "clauses": 10673, "proof_steps": 126918},
}


def check_ordinary_line_component_size(deletions):
    pin = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    prefix = Path(subprocess.check_output(["elan", "run", pin, "lean", "--print-prefix"],
                                          encoding="utf-8").strip())
    extension = ".exe" if platform == "nt" else ""
    formula = build_formula(deletions, (64 - deletions) // 2, one_line=True)
    with TemporaryDirectory(prefix="aimath-ordinary-line-core-") as directory:
        cnf = Path(directory) / "ordinary-line.cnf"
        proof = cnf.with_suffix(".lrat")
        formula.write(cnf)
        solver = subprocess.run([str(prefix / "bin" / ("cadical" + extension)), "--lrat=true",
                                 str(cnf), str(proof)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8", errors="replace")
        if solver.returncode != 20:
            raise ValueError(("The component bound was not certified", solver.stdout[-3000:]))
        checked = subprocess.check_output([str(prefix / "bin" / ("lean" + extension)), "--run",
                                           str(HERE / "CheckPebblingLRAT.lean"), str(cnf), str(proof)],
                                          encoding="utf-8").strip()
    print(checked, flush=True)
    count = int(checked.split()[-3])
    return len(formula.clauses), count


def compatible_patterns(holes, lines, patterns):
    counts = tuple((holes & line).bit_count() for line in lines)
    return tuple(quota for quota in patterns if all(c <= q for c, q in zip(counts, quota, strict=True)))


def complete_cuts(region, holes, row_patterns, column_patterns):
    free = ALL_SITES & ~(region | holes)
    for rows in row_patterns:
        needed = tuple(q - (holes & line).bit_count() for q, line in zip(rows, ROWS, strict=True))
        if any(n > (line & free).bit_count() for n, line in zip(needed, ROWS, strict=True)):
            continue
        order = tuple(sorted(range(8), key=lambda i: comb((ROWS[i] & free).bit_count(), needed[i])))
        for columns in column_patterns:
            demands = [q - (holes & line).bit_count() for q, line in zip(columns, COLUMNS, strict=True)]
            if any(n > (line & free).bit_count() for n, line in zip(demands, COLUMNS, strict=True)):
                continue

            def visit(i, added):
                if i == len(order):
                    yield holes | added
                    return
                row = order[i]
                allowed = tuple(j for j, n in enumerate(demands) if n and free & (1 << (8 * row + j)))
                for assigned in combinations(allowed, needed[row]):
                    for j in assigned:
                        demands[j] -= 1
                    yield from visit(i + 1, added | sum(1 << (8 * row + j) for j in assigned))
                    for j in assigned:
                        demands[j] += 1

            yield from visit(0, 0)


def check_balanced_large_targets(deletions):
    clauses, steps = check_ordinary_line_component_size(deletions)
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    catalog = near_balanced_components(neighbors, action, deletions)
    patterns = quota_patterns(deletions)
    region_orbits = closures = 0
    unresolved = set()
    for region, border in fragment_unions(catalog, action, deletions):
        if not compatible_patterns(border, ROWS, patterns) or not compatible_patterns(border, COLUMNS, patterns):
            continue
        region_orbits += 1
        for partial in relay_closures(region, border, neighbors, deletions):
            rows = compatible_patterns(partial, ROWS, patterns)
            columns = compatible_patterns(partial, COLUMNS, patterns)
            if not rows or not columns:
                continue
            closures += 1
            cover = relay_cover(region, border, partial, neighbors)
            if cover is not None and 2 * cover <= deletions:
                continue
            for cut in complete_cuts(region, partial, rows, columns):
                *fringe, _ = remaining_components(neighbors, cut)
                if sum(fringe) == region:
                    unresolved.add((region, cut))

    profiles = sum(exact_escape(region, cut, neighbors, deletions + 1)
                   for region, cut in sorted(unresolved))
    return {"components": len(catalog), "region_orbits": region_orbits, "closures": closures,
            "exact_cuts": len(unresolved), "profiles": profiles, "clauses": clauses, "proof_steps": steps}


def verify_balanced_large_targets(deletions):
    start = monotonic()
    if deletions not in EXPECTED:
        raise ValueError("Select eighteen or nineteen deletions")
    dependencies = ("balanced_core_cnf.py", "CheckPebblingLRAT.lean", "fiber_projection_cnf.py",
                    "near_balanced_checks.py", "heavy_box_frontier.py", "wide_cut_frontier.py",
                    "finite_checks.py", "six_cut_checks.py", "square_cut_search.py", "support_checks.py",
                    "ten_cut_checks.py", "lean-toolchain")
    files = {name: HERE / name for name in dependencies}
    files["balanced largest-component checker"] = Path(__file__).resolve()
    files["Lean factor cut audit"] = SOURCES / "LemkeFiberConnectivity.lean"
    expected = EXPECTED[deletions]
    checked = Cache().verify("certificate", f"pebbling/square/near-balanced/{deletions}/large",
                             {"edges": LEMKE[0], "deletions": deletions},
                             lambda: check_balanced_large_targets(deletions),
                             validate=lambda value: value == expected, files=files,
                             configuration={"all lines have at least two holes": True},
                             assumptions=[], complete=True)
    if checked != expected:
        raise ValueError(("Unexpected balanced cut census", checked))
    print(f"Verified the largest-component targets with {deletions} holes {checked} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deletions", type=int, choices=EXPECTED)
    verify_balanced_large_targets(parser.parse_args().deletions)
