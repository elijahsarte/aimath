"""OpenAI Codex. Check support for routes using stock outside the corner."""
from functools import lru_cache
from itertools import combinations, product

from corner_ten_local import ADJ, CORNER, FAR, NEAR, ROOT
from corner_frontier import path_need


@lru_cache(maxsize=None)
def max_mass_below(saving, odd):
    """Largest outside mass if every shortest path saves at most saving."""
    best = -1
    for root in range(saving//8+1):
        available = saving-8*root
        for near in product(range(available//4+1),repeat=4):
            caps = [(available-4*max(near[i],near[(i+1)%4]))//2
                    for i in range(4)]
            needed = odd-root%2-sum(x%2 for x in near)
            if not 0 <= needed <= 4:
                continue
            for odd_sites in combinations(range(4),needed):
                far = [cap-(cap-int(i in odd_sites))%2 for i,cap in enumerate(caps)]
                if min(far) >= 0:
                    best = max(best,root+sum(near)+sum(far))
    return best


def affordable_direct(mass, pile, odd, reserve, pure_cost=32):
    """Whether the outside parity bound pays the unreserved path cost."""
    needed = pure_cost+reserve-pile
    if needed <= 0:
        return True
    if pile < reserve or needed > 16:
        return False
    return mass-pile > max_mass_below(needed-1,odd-pile%2)


def check():
    sites = sorted(set(range(10))-{CORNER})
    paths = [(y,x,ROOT) for y in FAR for x in NEAR if x in ADJ[y]]
    for origin in sites:
        path = next(p for p in paths if origin in p)
        assert path_need([int(v == origin) for v in path]+[0,0]) <= 30
    checked = len(sites)
    for x in NEAR:
        gateway = set(FAR)&ADJ[x]
        usable = gateway|{x}
        for origin in sites:
            # If a site has a pair, it can either donate it directly to
            # a usable site or reserve one pebble on a usable site itself.
            v = origin if origin in usable else min(usable&ADJ[origin])
            y = v if v in gateway else min(gateway)
            assert path_need([int(v==y),int(v==x),0,0]) <= 14
            checked += 1
        for support in combinations(sites,8):
            v = min(usable&set(support))
            y = v if v in gateway else min(gateway)
            assert path_need([int(v==y),int(v==x),0,0]) <= 14
            checked += 1
    assert checked == 81
    for saving in range(9):
        brute = [-1]*10
        for r in range(saving//8+1):
            for a in product(range(saving//4+1),repeat=4):
                for b in product(range(saving//2+1),repeat=4):
                    if max(8*r+4*a[x-1]+2*b[y-5] for y,x,_ in paths) > saving:
                        continue
                    stock = (r,*a,*b)
                    odd = sum(v%2 for v in stock)
                    brute[odd] = max(brute[odd],sum(stock))
        assert brute == [max_mass_below(saving,o) for o in range(10)]
    print(checked,"outside-stock path checks")


if __name__ == "__main__":
    check()
