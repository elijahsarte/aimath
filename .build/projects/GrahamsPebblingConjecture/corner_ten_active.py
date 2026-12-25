"""OpenAI Codex. Exact two-pebble relay through a possibly active far fiber."""
from functools import lru_cache

from corner_ten_local import ADJ, CORNER, ROOT, allocations, nonroot_pair, solves


@lru_cache(maxsize=None)
def two_at_root(stock):
    if stock[ROOT] >= 2:
        return True
    for u,amount in enumerate(stock):
        if u == ROOT or amount < 2:
            continue
        moved = list(stock)
        moved[u] -= 2
        for v in ADJ[u]:
            moved[v] += 1
            if two_at_root(tuple(moved)):
                return True
            moved[v] -= 1
    return False


def check():
    sets = {}
    for mass in range(6,10):
        for row in allocations(mass,9):
            stock = (0,*row)
            ceiling = sum((v+1)//2 for v in row)
            if ceiling < 6 or solves(stock):
                continue
            good = tuple(x for x in range(1,10) if
                         solves(tuple(v+(i==x) for i,v in enumerate(stock))))
            sets[good] = max(sets.get(good,0),ceiling)
    assert len(sets) == 130
    candidates = 0
    available = {}
    for mass in range(7,16):
        for stock in allocations(mass,10):
            ceiling = sum((x+1)//2 for x in stock)
            if stock[ROOT] >= 2 or not 7 <= ceiling <= 10:
                continue
            boosted = (*stock[:-1],stock[CORNER]+2)
            # Include every direct pair and pair obtained using only neighbors.
            ready = {x for x in range(1,10) if boosted[x] >= 2 or
                     sum(boosted[v]//2 for v in ADJ[x] if v != ROOT) >= 2-boosted[x]}
            key = (ceiling,frozenset(ready))
            if key not in available:
                available[key] = [good for good,cap in sets.items()
                                  if cap+ceiling >= 16 and not ready.intersection(good)]
            if available[key] and two_at_root(stock):
                continue
            for good in available[key]:
                assert any(nonroot_pair(boosted,x) for x in good), (stock,good)
                candidates += 1
    assert candidates == 0
    maxima = []
    for q in (1,2,3):
        maximum = 0
        for mass in range(4,10):
            for row in allocations(mass,9):
                ceiling = sum((x+1)//2 for x in row)
                if ceiling >= 4 and not solves((0,*row[:-1],row[-1]+q)):
                    maximum = max(maximum,ceiling)
        maxima.append(maximum)
    assert maxima == [8,5,4]
    print("Boosted far ceiling caps:",maxima)
    double = 0
    for mass in range(6,10):
        for row in allocations(mass,9):
            ceiling = sum((x+1)//2 for x in row)
            if ceiling >= 6:
                q = 3 if ceiling == 9 else 4 if ceiling >= 7 else 5
                assert two_at_root((0,*row[:-1],row[-1]+q)), row
                double += 1
    print(double,"boosted two-credit route checks")
    print(len(sets),"good-site sets and",candidates,"pairs requiring a longer relay")


if __name__ == "__main__":
    check()
