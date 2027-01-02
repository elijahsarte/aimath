"""OpenAI Codex. Exact one-step routing in a cyclic, fully odd fiber."""
from itertools import product


def cyclic_yield(bundles, occupied):
    """Maximum arrivals after all far pairs send to one of two near sites."""
    size = len(bundles)
    pending = set(range(size))
    credits = 0
    while pending:
        component = {pending.pop()}
        while True:
            extra = {v for v in pending
                     if ((v-1) % size in component and bundles[(v-1) % size])
                     or ((v+1) % size in component and bundles[v])}
            if not extra:
                break
            pending -= extra
            component |= extra
        total = sum(bundles[v] + occupied[v] for v in component)
        credits += total//2
    return credits


def allocation_yield(bundles, occupied):
    count = len(bundles)
    return max(sum((occupied[i]+send[i]+bundles[i-1]-send[i-1])//2
                   for i in range(count))
               for send in product(*(range(s+1) for s in bundles)))


def check():
    profiles = 0
    for bundles in product(range(3), repeat=7):
        assert cyclic_yield(bundles, (1,)*7) == allocation_yield(bundles, (1,)*7)
        profiles += 1
    for s in range(2, 6):
        for bundles in product(range(2), repeat=s):
            for near in product(range(2), repeat=s):
                assert cyclic_yield(bundles, near) == allocation_yield(bundles, near)
                profiles += 1
    budgets = 0
    for pairs in (12, 13):
        for root in range(pairs+1):
            for near in range(pairs-root+1):
                for corner in range(pairs-root-near+1):
                    far = pairs-root-near-corner
                    local = 1+2*root+near
                    if corner >= 7:
                        lower = local + (7 + (corner-7)//2 + far + 7)//2
                    else:
                        q = far+corner
                        lower = local + (q//2 + 1 if q else 0)
                    assert lower >= 8
                    budgets += 1
    one_even = 0
    for pairs in (13, 14):
        for omitted in ("root", "near", "far", "corner"):
            far_odd = 7-int(omitted == "far")
            near_odd = 7-int(omitted == "near")
            for root in range(pairs+1):
                for near in range(pairs-root+1):
                    for corner in range(pairs-root-near+1):
                        far = pairs-root-near-corner
                        local = int(omitted != "root") + 2*root+near
                        if corner > far_odd:
                            total = far + far_odd + (corner-far_odd)//2
                            lower = local + (total+near_odd)//2
                        else:
                            q = far+corner
                            if omitted == "root" and q >= 2:
                                lower = local + (q+3)//2
                            else:
                                lower = local + (q+1)//2
                        assert lower >= 8
                        one_even += 1
    sparse_even = 0
    for pairs, even in ((12, 0), (13, 0), (13, 1), (14, 1), (14, 2), (15, 3)):
        for root_even, near_even, corner_even, far_even in product(
                range(2), range(4), range(2), range(4)):
            if root_even+near_even+corner_even+far_even != even:
                continue
            for root in range(pairs+1):
                for near in range(pairs-root+1):
                    for corner in range(pairs-root-near+1):
                        far = pairs-root-near-corner
                        far_odd = 7-far_even
                        extra = max(0, corner-far_odd)//2
                        total = far + min(corner, far_odd) + extra
                        local = 1-root_even + 2*root + near
                        if total >= 7:
                            components = max(1, far_even-extra)
                            lower = local + (total+7-near_even-components+1)//2
                        else:
                            lower = local + (total+int(near_even <= 1))//2
                        assert lower >= 8
                        sparse_even += 1
    print(profiles, "cyclic allocations and", budgets+one_even+sparse_even, "pair budgets")


if __name__ == "__main__":
    check()
