"""Exact finite checks of the parity potential and its six-cycle application."""

from itertools import product
from math import comb
from pathlib import Path

from finite_checks import adjacency, compositions, solver
from verify_python import Cache, HERE, SOURCES


WEIGHT_LIMIT = 12
CYCLE = adjacency(6, ((i, (i + 1) % 6) for i in range(6)))


def value(weight, odd, count):
    pairs, remainder = divmod(count, 2)
    return 2 * weight * pairs + odd * remainder


def coefficient_cases():
    coefficients = [(w, o) for w in range(WEIGHT_LIMIT + 1) for o in range(w + 1)]
    for (w, o), (v, p) in product(coefficients, repeat=2):
        if 2 * v <= 2 * w + p:
            yield w, o, v, p


def verify_coefficients():
    count = 0
    for w, o, v, p in coefficient_cases():
        # Removing two and adding one have the same cost changes in all
        # piles of the same parity, so two representatives suffice at each end.
        for source, target in product((2, 3), (0, 1)):
            after = value(w, o, source - 2) + value(v, p, target + 1)
            before = value(w, o, source) + value(v, p, target)
            if after > before:
                raise ValueError(("Potential increased", w, o, v, p, source, target))
            count += 1
    return count


def verify_cycle_root(root):
    other = (root + 3) % 6
    height = tuple(min((v - other) % 6, (other - v) % 6) for v in range(6))
    if height[root] != 3 or height[other] != 0 or any(
            abs(height[x] - height[y]) > 1 for x, row in enumerate(CYCLE) for y in row):
        raise ValueError("Invalid six-cycle height")
    solve = solver(CYCLE, root, 1)
    maximum = tuple(7 if v == other else 0 for v in range(6))
    if solve(maximum):
        raise ValueError("The seven-pebble lower-bound placement is solvable")
    checked = 0
    for state in compositions(8, 6):
        if not solve(state):
            raise ValueError(("Eight-pebble upper bound failed", root, state))
        checked += 1
    return {"root": root, "lower": 8, "upper": 8, "checked": checked}


def verify_potential():
    cache = Cache()
    settings = {"files": {"finite potential checks": Path(__file__).resolve(),
                          "finite reachability": HERE / "finite_checks.py",
                          "parity potential and retraction theorem": SOURCES / "Potential.lean"},
                "assumptions": [], "configuration": {"integer potential": True}, "complete": True}

    def compute():
        roots = []
        for root in range(6):
            def check():
                return verify_cycle_root(root)

            def valid(result):
                return result == {"root": root, "lower": 8, "upper": 8, "checked": comb(13, 5)}

            roots.append(cache.verify("certificate", f"pebbling/six-cycle/root/{root}", root,
                                      check, validate=valid, **settings))
        return {"local_moves": verify_coefficients(), "roots": roots}

    def validate(result):
        if result["local_moves"] != 4 * sum(1 for _ in coefficient_cases()):
            raise ValueError("Incomplete local coefficient cases")
        if result["roots"] != [{"root": root, "lower": 8, "upper": 8, "checked": comb(13, 5)}
                               for root in range(6)]:
            raise ValueError("Incomplete six-cycle coverage")
        return True

    result = cache.verify("checker", "pebbling/parity-potential", {"coefficients": WEIGHT_LIMIT,
                          "graph": CYCLE}, compute, validate=validate, **settings)
    print(f"Verified {result['local_moves']} local potential cases and "
          f"{sum(root['checked'] for root in result['roots'])} six-cycle placements.")
    return result


if __name__ == "__main__":
    verify_potential()
