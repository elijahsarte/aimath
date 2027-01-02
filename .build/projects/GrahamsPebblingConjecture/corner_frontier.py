"""OpenAI Codex. Exact limits of the present corner estimates."""
from itertools import product


def frontier(n, b, left_width):
    unresolved = []
    for k in range(2, 8):
        upper = (max(n-1+4*k, 7+8*k)-n)//2
        low = b-1-(b//2 if k < 6 else 0)
        initial = b-3 if k < 4 else low+b-2
        for e in range(initial+1, upper+1):
            mass = n+2*e
            pile = max(0, 2*mass-(7+8*k)) if mass > n-1+4*k else 0
            if k >= 4 and pile >= 40 and e <= ((left_width-1)//2)*(b-2):
                continue
            if k >= 4 and pile >= 48 and e <= ((left_width+2)//2)*(b-2)+low:
                continue
            unresolved.append((k,e,pile))
    return unresolved


def path_need(occupancy):
    target, *rest = reversed(occupancy)
    demand = max(0, 1-target)
    for count in rest:
        demand = max(0, 2*demand-count)
    return 2*demand


if __name__ == "__main__":
    for d in range(1, 8):
        for stock in product(range(4), repeat=d):
            assert path_need(stock) == max(0, 2**d-sum(2**i*c for i,c in enumerate(stock, 1)))
    assert not frontier(20,9,9)
    for k, e, pile in frontier(18,8,8):
        masks = [v for v in product(range(2), repeat=5) if path_need((*v, 0)) > pile]
        print(k, e, pile, len(masks))
