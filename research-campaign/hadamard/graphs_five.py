"""OpenAI Codex. Determinant replay for the low-edge degree-five cases."""

from collections import Counter

from graphs25 import replay
from shape_five import screen
from walk_four import refine, graphic


def run(m,kernel=None):
    _, matched = screen({m})
    sums = Counter()
    for _, rows, types, incidence, profiles in matched:
        for refinement in refine(types, incidence):
            sums["refinements"] += 1
            if not graphic(types, refinement):
                continue
            sums["graphic"] += 1
            count, checks, hits = replay(types, refinement, kernel)
            sums["graphs"] += count
            sums["checks"] += checks
            if hits:
                sums["hits"] += hits
                print("unresolved", m, rows, types, refinement, profiles, flush=True)
    if m == 17:
        assert sums == dict(refinements=1111, graphic=222, graphs=525, checks=17)
    if m == 21:
        assert sums == dict(refinements=2244, graphic=644, graphs=331542, checks=2332)
    if m == 26:
        assert sums == dict(refinements=8, graphic=5, graphs=4520, checks=52)
    print(m, dict(sums), flush=True)
    return sums


if __name__ == "__main__":
    import argparse
    from tempfile import TemporaryDirectory

    parser = argparse.ArgumentParser()
    parser.add_argument("edges", nargs="+", type=int)
    parser.add_argument("--compiled", action="store_true")
    args = parser.parse_args()
    if args.compiled:
        from gram_kernel import ModularKernel
        with TemporaryDirectory(prefix="aimath-hadamard-kernel-") as folder:
            kernel = ModularKernel(folder)
            for m in args.edges:
                run(m, kernel)
    else:
        for m in args.edges:
            run(m)
