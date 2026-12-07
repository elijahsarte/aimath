"""Python-only certificate gate, runnable in the repository or a prepared Lake workspace."""

import json
import sys
import time
from pathlib import Path

from finite_checks import LEMKE, rooted_check, validate_root


HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / ".build" / "aimath_verification.py").is_file())
SOURCES = HERE if (HERE / "Pebbling.lean").is_file() else REPO / "GrahamsPebblingConjecture"
sys.path.insert(0, str(REPO / ".build"))
from aimath_verification import Cache


def verify():
    cache = Cache()
    start = time.monotonic()
    deps = {"finite legal-move search": HERE / "finite_checks.py",
            "formal move semantics": SOURCES / "Pebbling.lean"}
    settings = dict(files=deps, complete=True, assumptions=[],
                    configuration={"model": "ordinary undirected integer pebbling"})

    def compute():
        graphs = []
        for index, edges in enumerate(LEMKE):
            roots = []
            for root in range(8):
                def run_root():
                    return rooted_check(edges, root)

                def check_root(result):
                    return validate_root(result, root)

                roots.append(cache.verify("certificate", f"pebbling/lemke/{index}/root/{root}",
                             {"vertices": 8, "edges": edges, "root_zero_based": root,
                              "base_threshold": 8, "minimal_ceiling_sum": 9, "prism_size": 16},
                             run_root, validate=check_root, **settings))
            graphs.append(roots)
        return graphs

    def validate(graphs):
        if len(graphs) != len(LEMKE) or any(len(roots) != 8 for roots in graphs):
            raise ValueError("Incomplete graph or root coverage")
        for roots in graphs:
            for root, result in enumerate(roots):
                validate_root(result, root)
        return True

    graphs = cache.verify("checker", "pebbling/minimal-lemke-cliques",
                          {"graphs": LEMKE, "roots": list(range(8))}, compute,
                          validate=validate, **settings)
    for index, roots in enumerate(graphs):
        print(f"L{index}: base placements {sum(r['base'] for r in roots)}, "
              f"minimal profiles {sum(r['profiles'] for r in roots)}, "
              f"exceptional root/profile pairs {sum(len(r['exceptional']) for r in roots)}, "
              f"prism extensions {sum(r['extensions'] for r in roots)}")
        for row in roots:
            for state in row["exceptional"]:
                print(f"  root {row['root']}, donor {state}, pairs {sum(a // 2 for a in state)}")
    stats = cache.stats(cache.run)
    print("Exact finite checks passed in %.2fs. " % (time.monotonic() - start)
          + json.dumps({k: stats[k] for k in ("hits", "misses", "newly_validated", "reused",
                                              "invalidated", "saved_seconds")}, sort_keys=True))
    return graphs


def verify_all():
    from nine_checks import verify_nine
    from support_checks import verify_support

    verify()
    verify_nine()
    verify_support()


if __name__ == "__main__":
    verify_all()
