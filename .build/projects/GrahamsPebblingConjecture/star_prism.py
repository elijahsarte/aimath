"""Exact local premises for the star reduction on the three minimal eight-vertex graphs."""
from itertools import combinations

from finite_checks import LEMKE, adjacency, prism, solver
from prism_seed import exceptional, threshold

# Root, unique concentrated site, and residual stock in the initial donor.
CASES = {
    (0, 1): (4, (0,0,0,1,9,1,1,1)),
    (1, 0): (3, (0,0,1,9,1,0,1,1)),
    (2, 0): (3, (0,0,1,9,1,0,1,1)),
    (2, 1): (7, (0,0,0,1,1,1,1,9)),
}


def verify():
    roots = boxes = triples = 0
    for index, edges in enumerate(LEMKE):
        rows = adjacency(8, ((a-1,b-1) for a,b in edges))
        for r in range(8):
            failures, first = exceptional(rows, r, 1, 8)
            cores, second = exceptional(rows, r, 2, 9)
            roots += 1
            boxes += first + second
            case = CASES.get((index, r))
            if failures or cores != ([] if case is None else [case[1]]):
                raise ValueError((index, r, failures, cores))
            if case is None:
                continue
            x, core = case
            if sum(core) != 13 or core[x] != 9 or any(core[v] > 1 for v in range(8) if v != x):
                raise ValueError(core)
            if threshold(rows, r, core) != (1,):
                raise ValueError(("One seed required", index, r))
            solves = solver(prism(rows), r, 1)
            # Eight extracted pairs and four residual pairs all send to x.
            credit = tuple(12 if v == x else 0 for v in range(8))
            for sites in combinations(range(8), 3):
                stock = tuple(int(v in sites) for v in range(8)) + credit
                if not solves(stock):
                    raise ValueError(("Unsolved triple", index, r, sites))
                triples += 1
            solves.cache_clear()
    if (roots, boxes, triples) != (24, 20178, 224):
        raise ValueError("Incomplete coverage")
    print("Verified", roots, "roots,", boxes, "boxes,", triples, "terminal triples")


if __name__ == "__main__":
    verify()
