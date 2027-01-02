"""Verify the spanning certificates and finite cases for nine-vertex Lemke graphs."""

import hashlib
import json
import time
from pathlib import Path

from finite_checks import rooted_check, validate_root
from verify_python import Cache, HERE, SOURCES


DATA = HERE / "lemke9.txt"
# The 306 published one-based line numbers and their unmodified graph6 rows.
CATALOGUE = "f9e3d8f2b76cf4036c955b59d807110da054e1605365ef21e988f6c2ded30c1f"
ORDER = 9


def decode_graph6(label):
    if len(label) != 7 or label[0] != chr(63 + ORDER) or any(
            not 63 <= ord(c) <= 126 for c in label[1:]):
        raise ValueError(f"Invalid nine-vertex graph6 label: {label!r}")
    bits = [(ord(c) - 63) >> i & 1 for c in label[1:] for i in range(5, -1, -1)]
    coordinates = [(a, b) for b in range(ORDER) for a in range(b)]
    return tuple(edge for edge, present in zip(coordinates, bits, strict=True) if present)


def representatives():
    rows = [line.split() for line in DATA.read_text(encoding="ascii").splitlines()]
    source = "".join(f"{number} {label}\n" for number, label, _, _ in rows)
    if hashlib.sha256(source.encode("ascii")).hexdigest() != CATALOGUE:
        raise ValueError("The graph rows differ from the published catalogue extract")
    graphs = {int(number): decode_graph6(label) for number, label, _, _ in rows}
    if len(rows) != 306 or len(graphs) != len(rows):
        raise ValueError("Incomplete nine-vertex catalogue")
    cover = {}
    for number, _, witness, permutation in rows:
        index, representative = int(number), int(witness)
        vertices = tuple(map(int, permutation))
        if sorted(vertices) != list(range(ORDER)):
            raise ValueError(f"Invalid spanning bijection for graph {index}")
        embedded = {tuple(sorted((vertices[a], vertices[b]))) for a, b in graphs[representative]}
        if not embedded <= set(graphs[index]):
            raise ValueError(f"Invalid spanning edge map for graph {index}")
        cover.setdefault(representative, []).append(index)
    return {index: (tuple((a + 1, b + 1) for a, b in graphs[index]), tuple(members))
            for index, members in sorted(cover.items())}


def verify_nine():
    start = time.monotonic()
    groups = representatives()
    cache = Cache()
    common = {"exact finite reachability": HERE / "finite_checks.py",
              "formal move semantics": SOURCES / "Pebbling.lean"}
    options = {"complete": True, "assumptions": [],
               "configuration": {"order": ORDER, "threshold": ORDER, "prism size": 2 * ORDER}}

    def compute():
        results = []
        for index, (edges, _) in groups.items():
            checked = []
            for root in range(ORDER):
                def run_root():
                    return rooted_check(edges, root, ORDER)

                def check_root(result):
                    return validate_root(result, root, ORDER)

                checked.append(cache.verify(
                    "certificate", f"pebbling/lemke9/{index}/root/{root + 1}",
                    {"edges": edges, "root": root}, run_root, validate=check_root,
                    files=common, **options))
            print(f"Nine-vertex representative {index}, covers {len(groups[index][1])} graphs. "
                  f"Exceptional profiles {sum(len(row['exceptional']) for row in checked)}, "
                  f"prism extensions {sum(row['extensions'] for row in checked)}.", flush=True)
            results.append((index, checked))
        return results

    def validate(results):
        if [index for index, _ in results] != list(groups):
            raise ValueError("Incomplete representative coverage")
        for _, checked in results:
            if len(checked) != ORDER:
                raise ValueError("Incomplete root coverage")
            for root, result in enumerate(checked):
                validate_root(result, root, ORDER)
        return True

    results = cache.verify(
        "checker", "pebbling/all-nine-vertex-lemke-cliques",
        {"catalogue": CATALOGUE, "representatives": tuple(groups.items())}, compute, validate=validate,
        files={**common, "spanning certificates": DATA}, **options)
    totals = dict.fromkeys(("base", "profiles", "exceptions", "extensions"), 0)
    for _, checked in results:
        for row in checked:
            totals["base"] += row["base"]
            totals["profiles"] += row["profiles"]
            totals["exceptions"] += len(row["exceptional"])
            totals["extensions"] += row["extensions"]
    print(f"Nine-vertex finite coverage for {len(groups)} representatives and 306 graphs. "
          + json.dumps(totals, sort_keys=True))
    stats = cache.stats(cache.run)
    print("Nine-vertex checks passed in %.2fs. " % (time.monotonic() - start)
          + json.dumps({key: stats[key] for key in ("hits", "misses", "newly_validated", "reused",
                                                    "invalidated", "saved_seconds")}, sort_keys=True))
    return results


if __name__ == "__main__":
    verify_nine()
