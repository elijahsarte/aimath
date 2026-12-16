"""OpenAI Codex. Scalar relaxations for coupled stocks at order twelve."""
from collections import Counter
from functools import lru_cache
from itertools import product


@lru_cache(maxsize=None)
def pair_savings(k, holes, axis):
    possible = []
    for credits in product(range(4-k//2), repeat=5):
        if any(a*b and (k >= 4 or max(a,b) >= 2)
               for a,b in zip(credits,credits[1:]+credits[:1])):
            continue
        kept = max(range(5),key=credits.__getitem__)
        deleted = [credits[(kept+i)%5] for i in range(1,5)]
        unmatched = deleted.index(0) if 0 in deleted else 0
        saved = int(deleted[unmatched] == 0)
        for i,b in enumerate(deleted):
            if i != unmatched:
                near = 11 if k >= 4 or b else 15
                far = (11,15,23)[b]
                saved += max(0,24-(near+far+24-holes-axis)//2)
        possible.append(saved)
    return min(possible)


def triplet_holes(pile, positive, heavy):
    if pile >= 28:
        return 5
    costs = [0]*heavy + [2]*(positive-heavy) + [4]*(5-positive)
    # The most expensive remaining triplets maximize the size of an
    # occupied set whose two cheapest members cannot be funded together.
    return next(i for i in range(5)
                if i == 4 or costs[i]+costs[i+1] > pile)


def fiber_gain(near_even, far_even, far_pairs, corner_pairs):
    odd = 5-far_even
    extra = max(0,corner_pairs-odd)//2
    total = far_pairs + min(corner_pairs,odd) + extra
    if total >= 5:
        return (total+5-near_even-max(1,far_even-extra)+1)//2
    if near_even <= 1:
        return (total+1)//2
    return max(0,total-(near_even//2-1))//2


def unresolved(k, excess, mass, pile):
    even = mass-12-2*excess
    pairs = mass-12-excess
    corner = pile//2
    corner_even = 1-pile%2
    for root_even,near_even in product(range(2),range(6)):
        far_even = even-root_even-near_even-corner_even
        if not 0 <= far_even <= 5:
            continue
        for root in range(pairs-corner+1):
            for near in range(pairs-corner-root+1):
                far = pairs-corner-root-near
                local = 1-root_even+2*root+near
                if local+fiber_gain(near_even,far_even,far,corner) > k:
                    continue
                # A concentrated far pile can send one arrival per four
                # pebbles, after taking the direct root and near credits.
                per_site = 2*(k-local)+1
                heavy = (far+per_site-1)//per_site
                if heavy > 5:
                    continue
                holes = triplet_holes(pile,max(5-far_even,heavy),heavy)
                axis = int(k >= 4 or pile >= 32) + int(k >= 6 or pile >= 48)
                if excess > pair_savings(k,holes,axis):
                    return True
    return False


def frontier():
    remaining = Counter()
    excluded = Counter()
    for k in range(2,8):
        upper = max(11+4*k,7+8*k)
        initial = 3 if k <= 3 else 6 if k <= 5 else 7
        for excess in range(initial+1,(upper-12)//2+1):
            for mass in range(12+2*excess,upper+1):
                minimum = max(0,2*mass-7-8*k) if mass > 11+4*k else 0
                for pile in range(minimum,mass+1):
                    if k >= 4 and pile >= 48:
                        near_holes = 6 if pile < 56 else 11
                        far_holes = 1 if pile < 56 else 6 if pile < 60 else 11
                        near_save = 12-(23-near_holes)//2
                        far_cap = 11 if k >= 6 else 15
                        far_save = max(0,12-(12+far_cap-far_holes)//2)
                        if excess <= 3*near_save + 4*far_save:
                            continue
                    if not unresolved(k,excess,mass,pile):
                        continue
                    if k == 3 and excess == 4:
                        excluded["three-credit relay"] += 1
                    elif k == 5 and excess <= 12 and pile >= 36:
                        excluded["five-credit equality"] += 1
                    elif k >= 6 and excess <= 10:
                        excluded["reserved pair relay"] += 1
                    elif k >= 6 and pile >= 48 and excess <= 24:
                        excluded["far saving and near rectangle"] += 1
                    elif k >= 6 and pile >= 40 and excess <= 18:
                        excluded["far saving and matching"] += 1
                    else:
                        remaining[k] += 1
    return remaining, excluded


if __name__ == "__main__":
    remaining, excluded = frontier()
    assert not remaining and sum(excluded.values()) == 140
    print(dict(excluded))
