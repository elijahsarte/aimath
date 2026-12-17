"""OpenAI Codex. Scalar relaxations for coupled stocks at order twelve."""
from collections import Counter
from functools import lru_cache
from itertools import product


@lru_cache(maxsize=None)
def pair_savings(k, holes, axis, width=5, optimize=False):
    possible = []
    order = 2*width+2
    for credits in product(range(4-k//2), repeat=width):
        if any(a*b and (k >= 4 or max(a,b) >= 2)
               for a,b in zip(credits,credits[1:]+credits[:1])):
            continue
        kept = max(range(width),key=credits.__getitem__)
        deleted = [credits[(kept+i)%width] for i in range(1,width)]
        standard = deleted.index(0) if 0 in deleted else 0
        choices = range(width-1) if optimize and k >= 4 else (standard,)
        best = 0
        for unmatched in choices:
            saved = int(deleted[unmatched] == 0)
            for i,b in enumerate(deleted):
                if i != unmatched:
                    near = order-1 if k >= 4 or b else max(order+3,15)
                    far = (order-1,max(order+3,15),max(order+7,23))[b]
                    root_holes = max(axis,2) if optimize and k >= 4 and b == 0 else axis
                    saved += max(0,2*order-(near+far+2*order-holes-root_holes)//2)
            best = max(best,saved)
        possible.append(best)
    return min(possible)


@lru_cache(maxsize=None)
def three_credit_saving(holes, axis, relay_cap=20, solo_cap=9, near_cap=9, pile=0):
    """Optimize retained core using both adjacent far bounds at order ten."""
    best_lower = 50
    mass_caps = (9,15,23)
    ceiling_caps = (9,10,16)
    for credits in product(range(3),repeat=4):
        if any(a*b and max(a,b)>=2 for a,b in zip(credits,credits[1:]+credits[:1])):
            continue
        for far in product(*(range(ceiling_caps[b]+1) for b in credits)):
            # Two funded pairs arriving from adjacent far fibers suffice.
            costs = [0 if c==2 else 64 if c==1 else
                     6 if L>=9 else 8 if L>=7 else 10 if L>=6 else 64
                     for c,L in zip(credits,far)]
            if any(costs[i-1]+costs[i] <= pile for i in range(4)):
                continue
            near = []
            for i in range(4):
                previous = (i-1)%4
                poor = axis > 0 or credits[previous] or credits[i]
                mass = 9 if poor else 15
                cap = 9 if poor else 10
                if credits[previous] or credits[i]:
                    cap = min(cap,near_cap)
                for j in (previous,i):
                    root_holes = int(bool(poor)) + int(axis == 2 or credits[j]==0)
                    cap = min(cap,20-far[j],(mass+mass_caps[credits[j]]+
                                           20-holes-root_holes)//2-far[j])
                    other = i if j == previous else previous
                    if credits[other] > 0:
                        cap = min(cap,relay_cap-far[j])
                    if far[j] > solo_cap:
                        cap = min(cap,9)
                if cap < 0:
                    break
                near.append(cap)
            if len(near) != 4:
                continue
            dropped = sum(far)+sum(near)
            cap = max(50-dropped+far[i]+near[i]+near[(i+1)%4] for i in range(4))
            best_lower = min(best_lower,cap)
    return best_lower


def triplet_holes(pile, positive, heavy, width=5):
    if pile >= 28:
        return width
    costs = [0]*heavy + [2]*(positive-heavy) + [4]*(width-positive)
    # The most expensive remaining triplets maximize the size of an
    # occupied set whose two cheapest members cannot be funded together.
    return next(i for i in range(width)
                if i == width-1 or costs[i]+costs[i+1] > pile)


def fiber_gain(near_even, far_even, far_pairs, corner_pairs, width=5):
    odd = width-far_even
    extra = max(0,corner_pairs-odd)//2
    total = far_pairs + min(corner_pairs,odd) + extra
    if total >= width:
        return (total+width-near_even-max(1,far_even-extra)+1)//2
    if near_even <= 1:
        return (total+1)//2
    return max(0,total-(near_even//2-1))//2


def unresolved(k, excess, mass, pile, width=5, optimize=False,
               relay_cap=20, solo_cap=9, near_cap=9):
    order = 2*width+2
    even = mass-order-2*excess
    pairs = mass-order-excess
    corner = pile//2
    corner_even = 1-pile%2
    for root_even,near_even in product(range(2),range(width+1)):
        far_even = even-root_even-near_even-corner_even
        if not 0 <= far_even <= width:
            continue
        for root in range(pairs-corner+1):
            for near in range(pairs-corner-root+1):
                far = pairs-corner-root-near
                local = 1-root_even+2*root+near
                if local+fiber_gain(near_even,far_even,far,corner,width) > k:
                    continue
                # A concentrated far pile can send one arrival per four
                # pebbles, after taking the direct root and near credits.
                per_site = 2*(k-local)+1
                heavy = (far+per_site-1)//per_site
                if heavy > width:
                    continue
                holes = triplet_holes(pile,max(width-far_even,heavy),heavy,width)
                axis = int(k >= 4 or pile >= 32) + int(k >= 6 or pile >= 48)
                saved = pair_savings(k,holes,axis,width,optimize)
                if optimize and width == 4 and k == 3:
                    saved = max(saved,three_credit_saving(
                        holes,axis,relay_cap,solo_cap,near_cap,min(20,2*(pile//2))))
                if excess > saved:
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
