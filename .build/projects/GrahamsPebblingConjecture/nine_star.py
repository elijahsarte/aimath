"""Check the three-layer endgame for stars with the nine-vertex representatives."""
from collections import Counter, defaultdict
from finite_checks import adjacency, compositions, prism, solver
from nine_checks import representatives
from prism_seed import exceptional


def classify(rows, root, cores):
    # Map each core to positions where one extra center pebble is insufficient.
    solve = solver(prism(rows), root, 1)
    profiles = {}
    for core in cores:
        initial = (0,)*9 + core
        if sum(core) != 14 or sum(x//2 for x in core) != 4 or solve(initial):
            raise ValueError(("Bad core", root, core))
        misses = set()
        for i in range(18):
            single = initial[:i] + (initial[i]+1,) + initial[i+1:]
            if solve(single):
                continue
            if i >= 9:
                raise ValueError(("Donor extension failed", core, i))
            misses.add(i)
            for j in range(9):
                if not solve(single[:j] + (single[j]+1,) + single[j+1:]):
                    raise ValueError(("Two seeds failed", core, i, j))
        profiles[core] = misses
    solve.cache_clear()
    return profiles


def survivors(profiles):
    # All choices of four unextracted pairs retain the initial parity vector.
    groups = defaultdict(dict)
    for core, misses in profiles.items():
        groups[tuple(x%2 for x in core)][tuple(x//2 for x in core)] = misses
    for parity, group in sorted(groups.items()):
        # Any original pair can be retained among four. Hence every possible
        # site occurs in at least one four-pair profile of this parity.
        sites = [i for i in range(9) if any(q[i] for q in group)]
        def expand(c):
            return tuple(c[sites.index(i)] if i in sites else 0 for i in range(9))
        for c in compositions(13, len(sites)):
            common = set(range(9))
            for z in compositions(4, len(sites)):
                if any(a > b for a,b in zip(z,c,strict=True)):
                    continue
                q = expand(z)
                if q not in group:
                    break
                common.intersection_update(group[q])
            else:
                yield parity, expand(c), common


def verify():
    totals = Counter()
    for index, (edges, _) in representatives().items():
        rows = adjacency(9, ((u-1,v-1) for u,v in edges))
        for r in range(9):
            base, n = exceptional(rows, r, 1, 9)
            if base:
                raise ValueError((index, r, base))
            cores, k = exceptional(rows, r, 2, 10)
            totals.update(roots=1, boxes=n+k, cores=len(cores))
            profiles = classify(rows, r, cores)
            solve = solver(prism(rows), r, 1)
            for parity, pairs, common in survivors(profiles):
                if sum(parity) != 6 or sum(pairs) != 13:
                    raise ValueError(("Invalid survivor", parity, pairs))
                totals["survivors"] += 1
                for c in [None, *sorted(common)]:
                    center = tuple(x + int(c == j) for j,x in enumerate(pairs))
                    for target in compositions(4-int(c is not None), 9):
                        if target[r]:
                            continue
                        if sum(x//2 for x in target) + int(c is not None) >= 2:
                            continue
                        if any(x >= 2 and j not in common for j,x in enumerate(target)):
                            continue
                        if not solve(target+center):
                            raise ValueError(("Unsolved prism", index, r, target, center))
                        totals["prisms"] += 1
            solve.cache_clear()
        print(index, totals, flush=True)
    if (totals["roots"], totals["boxes"], totals["cores"]) != (171, 401863, 86):
        raise ValueError(totals)
    return totals


if __name__ == "__main__":
    verify()
