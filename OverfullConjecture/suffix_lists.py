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


if __name__ == "__main__":
    rng = Random(19)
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
    print("2500 bipartite and 2700 complete suffix colorings verified")
