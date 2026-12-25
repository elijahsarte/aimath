"""Exhaustive witness checks for weighted star packing and slot pruning."""
from collections import Counter
from itertools import combinations_with_replacement


def witnesses(masks, pool, k):
    return {x for x in range(16) if x & ~pool == 0 and x.bit_count() <= k
            and all(x & m for m in masks)}


def prune(pool, pack, k):
    """Recompute the maximum load after each simultaneous deletion."""
    while True:
        loads = {i: sum(bool(m & i) for m in pack)
                 for i in (1, 2, 4, 8) if pool & i}
        d = max(loads.values(), default=0)
        new = sum(i for i, degree in loads.items()
                  if degree + max(k - 1, 0) * d >= len(pack))
        if new == pool:
            return pool
        pool = new


def run():
    stats = Counter()
    for n in range(5):
        for pack in combinations_with_replacement(range(16), n):
            masks = set(pack)
            loads = [sum(bool(i & m) for m in pack) for i in (1, 2, 4, 8)]
            for k in range(5):
                expected = witnesses(masks, 15, k)
                pool = prune(15, pack, k)
                assert witnesses(masks, pool, k) == expected
                stats["instances"] += 1
                if expected and pool != 15:
                    stats["feasible_pruned"] += 1
                    if pool & ~prune(15, masks, k) == 0 and pool != prune(15, masks, k):
                        stats["weighted_strict_improvements"] += 1
                for core in range(16):
                    d = max((v for j, v in enumerate(loads) if not core & (1 << j)),
                            default=0)
                    if n > k * d:
                        rest = {m for m in masks if m & core != core}
                        assert witnesses(rest | {core}, 15, k) == expected
                        stats["compressions"] += 1

    # Five cycle edges plus a common hub. No three petals are disjoint.
    cycle = [32 | (1 << i) | (1 << ((i + 1) % 5)) for i in range(5)]
    assert all(x & 32 for x in range(64)
               if x.bit_count() <= 2 and all(x & m for m in cycle))
    assert max(sum(bool(m & (1 << i)) for m in cycle) for i in range(5)) == 2
    return dict(stats)


if __name__ == "__main__":
    print(run())
