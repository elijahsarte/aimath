"""Exact local reach and occupied supports for the double-clique 10-vertex fiber."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

ROOT, CORNER = 0, 9
FLIP = (9,5,6,7,8,2,3,4,1,0)
NEAR, FAR = range(1,5), range(5,9)
ADJ = [set() for _ in range(10)]
for x,y in ([(ROOT,x) for x in NEAR] + [(CORNER,y) for y in FAR]
            + list(combinations(NEAR,2)) + list(combinations(FAR,2))
            + [(5+i,1+(i+d)%4) for i in range(4) for d in (0,1)]):
    ADJ[x].add(y)
    ADJ[y].add(x)


def allocations(total,n):
    if n == 1:
        yield (total,)
    else:
        for first in range(total+1):
            for rest in allocations(total-first,n-1):
                yield (first,*rest)


@lru_cache(maxsize=None)
def solves(stock):
    if stock[ROOT]:
        return True
    for u,amount in enumerate(stock):
        if amount < 2:
            continue
        moved = list(stock)
        moved[u] -= 2
        for v in ADJ[u]:
            moved[v] += 1
            if solves(tuple(moved)):
                return True
            moved[v] -= 1
    return False


@lru_cache(maxsize=None)
def nonroot_pair(stock, target):
    """Reach a pair at target using only nonroot vertices."""
    if stock[target] >= 2:
        return True
    for u,amount in enumerate(stock):
        if u == ROOT or amount < 2:
            continue
        moved = list(stock)
        moved[u] -= 2
        for v in ADJ[u]-{ROOT}:
            moved[v] += 1
            if nonroot_pair(tuple(moved),target):
                return True
            moved[v] -= 1
    return False


def check(flip=FLIP):
    for root in NEAR:
        assert all(len(ADJ[root]&ADJ[x]) >= 2 for x in range(10)
                   if x != root and x not in ADJ[root])
    for root in FAR:
        assert all(len(ADJ[root]&ADJ[x]) >= 2 for x in range(10)
                   if x != root and x not in ADJ[root])
    assert all({flip[v] for v in ADJ[u]} == ADJ[flip[u]] for u in range(10))
    exact = Counter()
    rows = []
    vertices = set(range(1,10))
    for mass in range(5,10):
        for row in allocations(mass,9):
            stock = (0,*row)
            ceiling = sum((x+1)//2 for x in row)
            if ceiling < 5 or solves(stock):
                continue
            exact[ceiling] += 1
            good = set()
            for x in range(1,10):
                added = list(stock)
                added[x] += 1
                if solves(tuple(added)):
                    good.add(x)
            assert len(good) >= {5:0,6:1,7:3,8:7,9:9}[ceiling], (stock,good)
            support = {x for x in vertices if stock[x]}
            rows.append((ceiling,stock,good,support))
            if ceiling >= 7:
                seen = {min(support)}
                while (new := set.union(*(ADJ[x] for x in seen)) & support) - seen:
                    seen |= new
                assert seen == support, stock
                assert all(x in support or ADJ[x] & support for x in range(1,10)), stock
    exceptions = []
    for (a,A,good,_),(b,B,_,support) in product(rows,repeat=2):
        if a+b < 14 or any(B[x] >= 2 for x in good):
            continue
        reach = good & support
        while reach and ((new := set.union(*(ADJ[x] for x in reach)) & support)-reach):
            reach |= new
        can = good | reach | (set.union(*(ADJ[x] for x in reach)) if reach else set())
        if not vertices <= can:
            exceptions.append((A,B,vertices-can))
        else:
            assert len(vertices-reach) <= 4
            if a+b >= 15:
                assert len(vertices-reach) <= 3
            if a+b >= 16:
                assert len(vertices-reach) <= 2
    assert exceptions == [
        ((0,0,0,0,0,1,1,1,1,1),(0,1,1,1,1,1,1,1,1,1),vertices),
        ((0,1,1,1,1,1,1,1,1,0),(0,1,1,1,1,0,0,0,0,3),{9}),
    ], (len(exceptions),exceptions[:3])
    # In the first exception two different donated sites can each send to
    # a distinct far vertex adjacent to the same near vertex of the cycle.
    for u,v in combinations(vertices,2):
        assert any(y != z and x in ADJ[y] & ADJ[z]
                   for y,z,x in product(FAR,FAR,NEAR)
                   if y != v and z != u and (y == u or y in ADJ[u])
                   and (z == v or z in ADJ[v]))
    boosted_checks = 0
    for (_,A,good,_),(_,B,_,_) in product(
            (row for row in rows if row[0]==6),
            (row for row in rows if row[0]==7)):
        boosted = (*B[:-1],B[CORNER]+3)
        assert any(nonroot_pair(boosted,x) for x in sorted(good)), (A,B)
        boosted_checks += 1
    assert boosted_checks == 3240
    print(boosted_checks,"three-donation far relays")
    two_checks = 0
    three_exceptions = []
    for (a,A,good,_),(b,B,_,_) in product(rows,repeat=2):
        if a+b >= 14:
            boosted_three = (*B[:-1],B[CORNER]+3)
            if not any(nonroot_pair(boosted_three,x) for x in sorted(good)):
                three_exceptions.append((A,B))
        if a+b < 15:
            continue
        boosted = (*B[:-1],B[CORNER]+2)
        assert any(nonroot_pair(boosted,x) for x in sorted(good)), (A,B)
        two_checks += 1
    assert two_checks == 1000
    assert three_exceptions == [((0,0,0,0,0,1,1,1,1,1),(0,1,1,1,1,1,1,1,1,1))]
    # Four at the left antipode of B can visit two adjacent
    # cyclic far sites, combine there with their singletons,
    # and send across to the matching singleton sites of A.
    y,z,x = 5,6,2
    assert {y,z} <= ADJ[CORNER]
    assert x in ADJ[y]&ADJ[z] and ROOT in ADJ[x]
    assert all(three_exceptions[0][0][v] == three_exceptions[0][1][v] == 1
               for v in (y,z))
    assert three_exceptions[0][1][CORNER]+3 == 4
    print(two_checks,"two-donation far relays and one exceptional three-donation route")
    print(dict(exact), len(exceptions), "exceptional pairs", solves.cache_info())


if __name__ == "__main__":
    check()
