"""OpenAI Codex. Exact cyclic saving estimates for order ten."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

from corner_twelve_frontier import unresolved
from corner_ten_pair import fuel_table


def check_far_costs():
    # Site 0 is the left antipode, 1..4 the left far vertices,
    # and 5..8 the left near vertices in the same right fiber.
    paths = [{0,1+i,5+(i+d)%4} for i,d in product(range(4),range(2))]
    unions = [a|b for a,b in combinations_with_replacement(paths,2)]
    weight = [2]+[4]*4+[8]*4
    bounds = {}
    for size in range(3,10):
        bounds[size] = max(32-max(sum(weight[v] for v in stock if v in route)
                                  for route in unions)
                           for stock in combinations(range(9),size))
    assert bounds == {3:24,4:24,5:22,6:14,7:8,8:8,9:6}
    # Far fiber mass is at most 9, so it has at least 2*L-9 odd sites.
    return tuple(bounds[2*L-9] if L >= 6 else 32 for L in range(10))


@lru_cache(maxsize=None)
def large_credit_saving(pile, costs, relay_floor=3, pair_fuel=(), outside=0,
                        three_corner_pairs=False):
    minimum = 99
    allowed_by_far = [9]*10
    if pair_fuel:
        allowed_by_far = [
            max(a for a in range(10) if pile < pair_fuel[a][b])
            for b in range(10)
        ]
    for L in product(range(10),repeat=4):
        direct_cost = 30 if outside else 32
        if any(direct_cost+costs[b] <= pile for b in L):
            continue
        if any(costs[L[i-1]]+costs[L[i]] <= pile for i in range(4)):
            continue
        far = [10-b for b in L]
        near = []
        for i in range(4):
            adjacent = min(far[i-1],far[i])
            delivery = min(costs[L[i-1]],costs[L[i]])
            pair_floor = max(relay_floor, 4 if pile >= 28 else 3)
            allowed = min(allowed_by_far[L[i-1]],allowed_by_far[L[i]])
            stocked_near_cost = 14 if outside >= 8 else 16
            near.append(max(1, pair_floor-adjacent,
                            5 if three_corner_pairs and 7 in (L[i-1],L[i]) else 1,
                            10-allowed,
                            3 if pile >= 48 or delivery+stocked_near_cost <= pile else 1,
                            6 if pile >= 56 else 1, 10 if pile >= 60 else 1))
        total = sum(far)+sum(near)
        best_rotation = max(total-far[i]-near[i]-near[(i+1)%4] for i in range(4))
        minimum = min(minimum,best_rotation)
    return minimum


def check():
    costs = check_far_costs()
    pair_fuel = fuel_table()
    pair_cap = [max(a+b for a,b in product(range(10),repeat=2)
                    if pile < pair_fuel[a][b]) for pile in range(64)]
    assert [large_credit_saving(z,costs) for z in (25,38,40,44,48,54,56,60)] == [
        11,14,15,17,19,20,27,35]
    remaining = Counter()
    high = []
    classes = Counter()
    for k in range(2,8):
        upper = max(9+4*k,7+8*k)
        settled = 2 if k <= 3 else 4 if k <= 5 else 5
        for e in range(settled+1,(upper-10)//2+1):
            for mass in range(10+2*e,upper+1):
                minimum = max(0,2*mass-7-8*k) if mass > 9+4*k else 0
                if k == 3 and e == 3:
                    continue
                for pile in range(minimum,mass+1):
                    if 4 <= k <= 5:
                        # Keep an active far vertex when available. The
                        # remaining active vertex can go unmatched.
                        if e <= 2*(20-pair_cap[pile]):
                            continue
                    if k >= 6:
                        relay_floor = (7 if k == 7 and e >= 14 else
                                       6 if e >= 8 else 5)
                        if e <= large_credit_saving(pile,costs,relay_floor,pair_fuel,
                                                    outside=(8 if mass-pile >= 8 else int(mass>pile)),
                                                    three_corner_pairs=(k==7 and pile>=6
                                                                        and relay_floor>=7)):
                            continue
                    if unresolved(k,e,mass,pile,width=4,optimize=True):
                        remaining[k] += 1
                        classes[k,e] += 1
                        if k == 7:
                            high.append((e,mass,pile))
    assert remaining == {3:50,5:84}
    print(dict(remaining))
    print("Counts by credits and excess:", dict(classes))
    print("Seven credits:", high)


if __name__ == "__main__":
    check()
