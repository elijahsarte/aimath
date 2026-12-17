"""OpenAI Codex. Check support for routes using stock outside the corner."""
from itertools import combinations

from corner_ten_local import ADJ, CORNER, FAR, NEAR, ROOT
from corner_frontier import path_need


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
    print(checked,"outside-stock path checks")


if __name__ == "__main__":
    check()
