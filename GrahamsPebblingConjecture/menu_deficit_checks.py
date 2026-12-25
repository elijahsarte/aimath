"""Maximum-cardinality suffix packing with a dual witness."""
from collections import Counter
from itertools import combinations_with_replacement, product

from menu_packing_checks import pack


def maximum_pack(points, e, t, starts):
    """Return menus in input order (None for rejected), and a tight split if needed."""
    end = e + t
    changes = Counter(s for s in starts if s <= end)
    for x, y in points:
        left, right = e - y, min(end, x + t)
        if left <= right:
            changes[left] -= 1
            if right < end:
                changes[right + 1] += 1

    deficit = peak = 0
    witness = None
    for i in sorted(changes):
        deficit += changes[i]
        if deficit > peak:
            peak, witness = deficit, i

    keep = sorted(range(len(starts)), key=starts.__getitem__)[peak:]
    menus, gap = pack(points, e, t, [starts[k] for k in keep])
    assert gap is None
    result = [None] * len(starts)
    for k, menu in zip(keep, menus, strict=True):
        result[k] = menu
    return result, witness


def check(points, starts, end):
    menus, witness = maximum_pack(points, end, 0, starts)
    # Bit masks represent individual integer splits on the small test domain.
    masks = [sum(1 << (i + 1) for i in range(max(-1, end-y), min(x, end)+1))
             for x, y in points]
    needs = [sum(1 << (i + 1) for i in range(s, end+1)) for s in starts]
    best = 0
    for owners in product(range(len(starts)), repeat=len(points)):
        covered = [0] * len(starts)
        for k, mask in zip(owners, masks):
            covered[k] |= mask
        best = max(best, sum(c & n == n for c, n in zip(covered, needs)))
        if best == len(starts):
            break
    lost = menus.count(None)
    assert lost == len(starts) - best
    used = set()
    for need, menu in zip(needs, menus):
        if menu is None:
            continue
        for j in menu:
            assert 0 <= j < len(points) and j not in used
            used.add(j)
            need &= ~masks[j]
        assert not need
    if lost:
        assert witness <= end
        assert lost == sum(s <= witness for s in starts) - sum(
            end-y <= witness <= x for x, y in points)
    else:
        assert witness is None


if __name__ == "__main__":
    count = 0
    for end in (-1, 1):
        types = [(r, end-l) for l in range(-1, end+1)
                 for r in range(l, end+1)] + [(-1, end)]
        requests = [ss[::-1] for d in range(4) for ss in
                    combinations_with_replacement(range(-1, end+2), d)]
        for n in range(5):
            for points in combinations_with_replacement(types, n):
                for starts in requests:
                    check(points, starts, end)
                    count += 1
    big = 10**50
    assert maximum_pack([(0, big)], big, -3, [big-2, 0]) == ([[], None], 0)
    assert maximum_pack([(big-1, big)], big, 2, [0]) == ([None], big+2)
    print(count, "exhaustive cases plus two large-coordinate tests passed")
