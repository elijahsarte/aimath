"""Constructive list coloring for the balanced bipartite suffix."""
from random import Random


def color_suffix(b, lists):
    # The auxiliary cyclic coloring orders choices in opposite directions.
    def rank(e):
        return sum(e) % b

    remaining = {e: set(xs) for e, xs in lists.items()}
    assert all(0 <= i < b and 0 <= j < b and len(xs) >= b
               for (i, j), xs in remaining.items())
    result = {}
    while remaining:
        color = min(min(xs) for xs in remaining.values())
        proposals = [[] for _ in range(b)]
        for e, xs in remaining.items():
            if color in xs:
                proposals[e[0]].append(e)
        for row in proposals:
            row.sort(key=rank, reverse=True)
        free = list(range(b))
        held = {}
        while free:
            i = free.pop()
            if not proposals[i]:
                continue
            e = proposals[i].pop()
            j = e[1]
            if j not in held or rank(e) > rank(held[j]):
                if j in held:
                    free.append(held[j][0])
                held[j] = e
            else:
                free.append(i)
        for e in held.values():
            result[e] = color
            del remaining[e]
        for e, xs in remaining.items():
            if color in xs:
                assert any((e[0] == f[0] and rank(f) < rank(e)) or
                           (e[1] == f[1] and rank(f) > rank(e))
                           for f in held.values())
                xs.remove(color)
                assert xs
    return result


def suffix_edges(m, forbidden, d):
    """Extend the already colored prefix over the complete suffix."""
    b = m//2
    assert m == 2*b and len(forbidden) == m
    used = [set(row) for row in forbidden]
    palette = set(range(d))
    answer = {}
    for start in (0, b):
        for i in range(start, start+b):
            for j in range(i+1, start+b):
                c = min(palette-used[i]-used[j])
                answer[i, j] = c
                used[i].add(c)
                used[j].add(c)
    lists = {(i, j): palette-used[i]-used[j+b]
             for i in range(b) for j in range(b)}
    for (i, j), c in color_suffix(b, lists).items():
        answer[i, j+b] = c
    return answer


def two_stars(d, cut, neighbors, joined):
    """Color the two dense stars, using labels 0 and 1 for their centers."""
    palette = set(range(d))
    spare = palette-cut[0]-cut[1]
    answer = {}
    if joined:
        answer[0, 1] = spare.pop()
    occupied = [row.copy() for row in cut]
    for i in (0, 1):
        pending = set(neighbors[i])
        other = cut[1-i]
        excess = max(0, len(pending)-len(other))
        assert excess <= len(spare)
        for color in sorted(spare)[:excess]:
            j = next(j for j in pending if color not in occupied[j])
            answer[i, j] = color
            pending.remove(j)
            occupied[j].add(color)
        for j, color in zip(sorted(pending), sorted(other)):
            answer[i, j] = color
            occupied[j].add(color)
    return answer


def suffix_size(t, k):
    """Minimize the sufficient exterior threshold over integral half sizes."""
    from math import isqrt
    root = isqrt(3*k)
    for s in (root, root+1):
        if s*(t-2*k-2*s-8) > 6*k:
            b = k+s+1
            assert t-2*b >= 2 and (s+4)*(t-2*b+2) > 2*(2*t-k)
            return 2*b
    return None


def failure_cost(t, k):
    """Minimum cut mass forcing all suffix tests to fail when the budget permits failure."""
    length = (t-2*k-2)//2
    assert length >= 1 and k >= 4
    return length*(length+9)-(1-t%2)*(length+4)


def extremal_cut(t, k):
    length = (t-2*k-2)//2
    degrees = [s+4 for s in range(length, 0, -1) for _ in range(2)]
    if t % 2 == 0:
        degrees.pop(0)
    degrees.extend([0]*(t-len(degrees)))
    assert sum(degrees) == failure_cost(t, k)
    for s in range(1, length+1):
        m = 2*(k+s+1)
        assert degrees[-m]+degrees[-m//2] == s+4
    return degrees


def adaptive_suffix(degrees, k):
    """Find the smallest even suffix passing the cut-degree test."""
    t = len(degrees)
    assert k >= 4 and t >= 2*k+4
    assert list(degrees) == sorted(degrees, reverse=True)
    assert min(degrees) >= 0 and sum(degrees) <= 2*t-k
    length = (t-2*k-2)//2
    for s in range(1, length+1):
        m = 2*(k+s+1)
        if degrees[-m]+degrees[-m//2] <= s+3:
            return m
    assert failure_cost(t, k) <= 2*t-k
    assert length**2+2*length-1 <= 2*t-k
    return None


def failure_witness(t, k):
    """Minimum-mass failed profile within the cut budget, or None."""
    from itertools import combinations_with_replacement
    length = (t-2*k-2)//2
    assert k >= 4 and length >= 1
    d = 2*t-k
    if length*(length+2)-1 > d:
        return None
    if k+3 >= 3*length:
        return extremal_cut(t, k) if failure_cost(t, k) <= d else None
    best = None
    # y_s is nondecreasing with s and takes values in {0,1,2,3}.
    for ys in combinations_with_replacement(range(4), length):
        floor = [0]*t
        for s, y in enumerate(ys, 1):
            b = k+s+1
            floor[-b] = max(floor[-b], y)
            floor[-2*b] = max(floor[-2*b], s+4-y)
        for i in reversed(range(t-1)):
            floor[i] = max(floor[i], floor[i+1])
        if sum(floor) <= d and (best is None or sum(floor) < sum(best)):
            best = floor
    return best


def extended_failure(t, k):
    """Return a minimum obstruction or None for the extended suffix test."""
    assert k >= 6 and t >= 2*k+4
    d = 2*t-k
    length = (t-2*k-2)//2
    if failure_cost(t, k) > d:
        return None
    if k >= 3*length+13:
        r = length+4
        cost = r*(r+1)-(1-t%2)*r
        if cost > d:
            return None
        cut = [v for v in range(r, 0, -1) for _ in range(2)]
        if t % 2 == 0:
            cut.pop(0)
        return cut+[0]*(t-len(cut))
    assert length <= 9
    # A partial tuple already forces a decreasing envelope. Adding a
    # constraint can only raise it, so prune against the best full cost.
    ymax = d//(t-t//2+1)
    assert ymax <= 3
    best, limit = None, d+1

    def extend(j, floor, cut, cost):
        nonlocal best, limit
        if j > length+4:
            best, limit = cut, cost
            return
        b = k-3+j
        a = t-2*b+1
        if min(a*j, a*((j+1)//2)+b*(j//2)) >= limit:
            return
        # unitFloor clips a jump using the previous left entry, which
        # is already forced at this position. Sortedness gives x >= ceil(j/2),
        # so the second floor can also be clipped at floor(j/2).
        for y in range(floor, min(floor+1, ymax, j//2)+1):
            candidate = cut.copy()
            total = cost
            for end, height in ((a, j-y), (a+b, y)):
                for i in reversed(range(end)):
                    if candidate[i] >= height:
                        break
                    total += height-candidate[i]
                    candidate[i] = height
            if total < limit:
                extend(j+1, y, candidate, total)

    extend(1, 0, [0]*t, 0)
    return best


def check_extended():
    improved = 0
    for k in range(6, 501):
        for t in range(2*k+4, 5*k+14):
            cut = extended_failure(t, k)
            if cut is None:
                if failure_cost(t, k) <= 2*t-k:
                    improved += 1
                    if k <= 20:
                        print(k, t, "extended")
                break
            assert sum(cut) <= 2*t-k and cut == sorted(cut, reverse=True)
            assert all(cut[-2*b]+cut[-b] > b-k+2 for b in range(k-2, t//2+1))
        else:
            raise AssertionError(k)
    print(improved, "improved first orders")


def check_overlap():
    count = 0
    for length in range(1, 11):
        for k in range(4, 3*length-3):
            for parity in (0, 1):
                t = 2*k+2+2*length+parity
                d = 2*t-k
                if length*(length+2)-1 > d:
                    continue
                witness = failure_witness(t, k)
                cost = failure_cost(t, k)
                if cost <= d:
                    assert witness is not None and sum(witness) == cost
                    assert adaptive_suffix(extremal_cut(t, k), k) is None
                else:
                    assert witness is None
                count += 1
    print(count, "overlapping parameter cases verified")


def check_small_profiles():
    # Exhaustively compare the envelope with all budget-feasible partitions.
    def partitions(t, budget, cap):
        if not t or not budget:
            yield [0]*t
            return
        for head in range(min(cap, budget)+1):
            if not head:
                yield [0]*t
            else:
                for tail in partitions(t-1, budget-head, head):
                    yield [head]+tail

    for k in (4, 5, 6):
        for t in range(2*k+4, 2*k+10):
            d = 2*t-k
            exact = failure_witness(t, k)
            if exact is not None:
                assert adaptive_suffix(exact, k) is None
            limit = d if exact is None else sum(exact)-1
            for xs in partitions(t, limit, limit):
                assert adaptive_suffix(xs, k) is not None


def check_adaptive(rng):
    for k in range(4, 501):
        t = 2*k+4
        while True:
            length = (t-2*k-2)//2
            d = 2*t-k
            if k+3 >= 3*length:
                example = extremal_cut(t, k)
                if sum(example) <= d:
                    assert adaptive_suffix(example, k) is None
            if failure_cost(t, k) > d:
                break
            t += 1
        for _ in range(5):
            cut = [0]*t
            for _ in range(d):
                cut[rng.randrange(t)] += 1
            cut.sort(reverse=True)
            m = adaptive_suffix(cut, k)
            assert m is not None and cut[-m]+cut[-m//2] <= m//2-k+2


def check_stars(rng):
    count = 0
    for k in range(4, 31):
        t = next(n for n in range(2*k, 5*k+14) if suffix_size(n, k))
        d = 2*t-k
        for x in range(t-k+1, d//2+1):
            for y in range(x, d-x+1):
                for joined in (0, 1):
                    if x+y+joined > d:
                        continue
                    cut = [set(range(y)), set(range(y, y+x))]+[set() for _ in range(t-2)]
                    for color in range(x+y, d):
                        cut[rng.randrange(2, t)].add(color)
                    neighbors = [rng.sample(range(2, t), min(t-2, d-len(cut[i])-joined))
                                 for i in (0, 1)]
                    answer = two_stars(d, cut, neighbors, joined)
                    expected = {(i, j) for i in (0, 1) for j in neighbors[i]}
                    if joined:
                        expected.add((0, 1))
                    assert set(answer) == expected
                    for (i, j), color in answer.items():
                        assert 0 <= color < d and color not in cut[i] | cut[j]
                        cut[i].add(color)
                        cut[j].add(color)
                    count += 1
    return count


if __name__ == "__main__":
    rng = Random(19)
    for k in range(4, 501):
        for t in range(2*k, 5*k+14):
            if suffix_size(t, k):
                assert all(s*(t-1-2*k-2*s-8) <= 6*k for s in range(1, t))
                break
        else:
            raise AssertionError(k)
    check_extended()
    check_overlap()
    check_small_profiles()
    check_adaptive(rng)
    print(check_stars(rng), "two-star colorings verified")
    for b in range(2, 7):
        for _ in range(500):
            lists = {(i, j): rng.sample(range(3*b), b)
                     for i in range(b) for j in range(b) if rng.randrange(5)}
            answer = color_suffix(b, lists)
            assert answer.keys() == lists.keys()
            assert all(c in lists[e] for e, c in answer.items())
            for side in (0, 1):
                assert len({(e[side], c) for e, c in answer.items()}) == len(lists)
    for t in range(14, 41):
        d = 2*t-3
        for b in range(2, 7):
            m = 2*b
            for _ in range(20):
                cut = rng.randrange((b-1)//2+1)
                sizes = [b-1-cut]+[cut]*(m-1)
                forbidden = [set(rng.sample(range(d), t-m+c)) for c in sizes]
                answer = suffix_edges(m, forbidden, d)
                assert len(answer) == m*(m-1)//2
                for i in range(m):
                    colors = {c for e, c in answer.items() if i in e}
                    assert len(colors) == m-1 and colors.isdisjoint(forbidden[i])
    for k in range(4, 21):
        for s in range(1, 7):
            b = k+s+1
            h = rng.randrange(2, 20)
            d = 2*(h+2*b)-k
            for mid in range(4):
                sizes = [s+3-mid]*b+[mid]*b
                forbidden = [set(rng.sample(range(d), h+c)) for c in sizes]
                answer = suffix_edges(2*b, forbidden, d)
                for i in range(2*b):
                    colors = {c for e, c in answer.items() if i in e}
                    assert len(colors) == 2*b-1 and colors.isdisjoint(forbidden[i])
    print("408 split-palette suffixes verified")
    print("2500 bipartite and 2700 complete suffix colorings verified")
