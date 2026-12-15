"""Reprice the 12 recorded frontier cells on the stronger antipodal branch."""
from hybrid import THRESHOLD, Q, R, hybrid, key, read, upper_sqrt
from conditional_cover56 import parity_caps, moments
from radius_cover47 import cell_lower, corners


def price_points():
    # Conditional dual slopes are the sums of the nonnegative multipliers.
    cells = [tuple(map(Q, c)) for _, c in read("frontier59.json")]
    nodes = {k for c in cells for k in corners(c)}
    assert len(set(cells)) == len(cells) == 12 and len(nodes) == 33
    special = read("conditional59_data.json")
    assert len(set(map(key, special))) == len(special) == 26
    other = nodes - set(map(key, special))
    dual = special + [r for r in read("conditional54_data.json") if key(r) in other]
    prices = {key(r): (hybrid(r), sum(map(Q, r["lambda"]))) for r in dual}
    assert len(prices) == len(dual) == 28 and set(prices) <= nodes
    for k in nodes - set(prices):
        # An even lower bound threshold minus an independent odd loss
        # needs no retuning of the conditional Parseval budget.
        assert k[1] == Q("0.99999")
        ms = moments(*k)
        costs = []
        for rho in map(Q, ['.76','.78','.80','.82','.84','.86','.88','.90']):
            cap, _, odd, tail = parity_caps(rho)
            costs.append(upper_sqrt(cap*(sum(odd[j]*m for j,m in ms.items())+tail)))
        prices[k] = (THRESHOLD-min(costs), Q(1))
    assert set(prices) == nodes
    return cells, prices


def floor(cells, prices, raised):
    assert THRESHOLD <= raised < R
    values = {k:v+l*(raised-THRESHOLD) for k,(v,l) in prices.items()}
    return min(cell_lower(c, values) for c in cells)


if __name__ == "__main__":
    assert __debug__ and THRESHOLD == Q(".4485705")
    cells, prices = price_points()
    raised=Q(".44857182")
    baseline=floor(cells, prices, THRESHOLD)
    result=floor(cells, prices, raised)
    assert result > Q(".448570313") and result-baseline > Q(".000001319")
    print(raised, float(baseline), float(result), flush=True)
