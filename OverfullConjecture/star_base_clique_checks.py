"""Construct rank-zero clique rows and compare with a width knapsack."""
from collections import Counter
from itertools import combinations


def schedule(n, m, d):
    """Yield disjoint edge/triangle blocks per row, rotating across rows."""
    slots = n*d
    h, rem = divmod(n, 3)
    triangles = min(h*m, slots//3)
    edges = min(m if rem == 2 else m-triangles//h, (slots-3*triangles)//2)
    cursor = 0
    for i in range(m):
        count = min(h, triangles)
        triangles -= count
        blocks = []
        for width in [3]*count + [2]*(i >= m-edges):
            blocks.append(tuple((cursor+j) % n for j in range(width)))
            cursor += width
        if blocks:
            yield blocks


def check():
    cases = 0
    for n in range(2, 41):
        best = [0]*(8*n+1)
        for m in range(10):
            if m:
                best = [max(best[s-w]+2*w//3 for w in range(min(n, s)+1))
                        for s in range(len(best))]
            for d in range(9):
                loads = Counter()
                score = 0
                rows = list(schedule(n, m, d))
                assert len(rows) <= m
                for row in rows:
                    used = set()
                    for block in row:
                        assert used.isdisjoint(block)
                        used.update(block)
                        pairs = list(combinations(block, 2))
                        cap = max(Counter(x for pair in pairs for x in pair).values())
                        score += (len(pairs)+cap-1)//cap
                    assert len(used) == sum(map(len, row))
                    loads.update(used)
                assert max(loads.values(), default=0) <= d
                assert score == best[n*d], (n, m, d, score, best[n*d])
                cases += 1
    print(f"Verified {cases} rank-zero schedules")


if __name__ == "__main__":
    check()
