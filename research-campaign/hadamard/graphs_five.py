"""OpenAI Codex. Determinant replay for the low-edge degree-five cases."""

from collections import Counter

from graphs25 import replay
from shape_five import screen
from walk_four import refine, graphic


def run(m):
    _, matched = screen({m})
    sums = Counter()
    for _, rows, types, incidence, profiles in matched:
        for refinement in refine(types, incidence):
            sums["refinements"] += 1
            if not graphic(types, refinement):
                continue
            sums["graphic"] += 1
            count, checks, hits = replay(types, refinement)
            sums["graphs"] += count
            sums["checks"] += checks
            if hits:
                sums["hits"] += hits
                print("unresolved", m, rows, types, refinement, profiles, flush=True)
    if m == 17:
        assert sums == dict(refinements=1111, graphic=222, graphs=525, checks=17)
    print(m, dict(sums), flush=True)
    return sums


if __name__ == "__main__":
    from sys import argv

    for m in map(int, argv[1:]):
        run(m)
