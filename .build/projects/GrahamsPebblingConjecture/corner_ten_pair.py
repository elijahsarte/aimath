"""Exact two-path fuel bounds for two adjacent order-ten fibers."""
from itertools import combinations, combinations_with_replacement

from corner_ten_local import ADJ, CORNER, FAR, NEAR, ROOT, allocations, solves


def maximal(masks):
    return [p for p in masks if all(p == q or p&q != p for q in masks)]


def path_masks():
    weights, paths = {}, set()
    for y in FAR:
        for x in ADJ[y] & set(NEAR):
            left = (CORNER,y,x,ROOT)
            for right_steps in combinations(range(5),2):
                i, j, mask = 0, 0, 0
                for step in range(5):
                    i += step not in right_steps
                    j += step in right_steps
                    if j and i < 3:
                        bit = left[i]-1+9*(j-1)
                        weights[bit] = 2**(step+1)
                        mask |= 1 << bit
                paths.add(mask)
    paths = maximal(paths)
    unions = maximal({p|q for p,q in combinations_with_replacement(paths,2)})
    assert len(paths) == 24 and len(unions) == 168
    return weights, unions


def fuel_table():
    weights, unions = path_masks()
    totals = [0]*(1<<18)
    for i in range(1,len(totals)):
        bit = i&-i
        totals[i] = totals[i-bit]+weights[bit.bit_length()-1]
    support = {}
    for mass in range(10):
        for row in allocations(mass,9):
            if not solves((0,*row)):
                mask = sum((x > 0) << i for i,x in enumerate(row))
                ceiling = sum((x+1)//2 for x in row)
                support[mask] = max(support.get(mask,0),ceiling)
    assert len(support) == 512
    table = [[0]*10 for _ in range(10)]
    for A,a in support.items():
        for B,b in support.items():
            if a+b >= 10:
                stock = (A << 9)|B
                fuel = 64-max(totals[stock&route] for route in unions)
                table[a][b] = max(table[a][b],fuel)
    # A larger maximum ceiling for one support also covers a smaller
    # actual ceiling with that support. Entries below sum ten were
    # intentionally omitted and retain the stock-free bound 64.
    return tuple(tuple(64 if a+b < 10 else max(
        table[i][j] for i in range(a,10) for j in range(b,10))
        for b in range(10)) for a in range(10))


if __name__ == "__main__":
    print(*fuel_table(),sep="\n")
