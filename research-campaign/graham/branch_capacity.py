"""OpenAI Codex. Exact capacity allowing every choice of a depth-three route."""
from itertools import combinations_with_replacement,product


def direct(branches,masks):
    # One gateway per branch. Each depth-three site can choose any
    # branch in its mask. A single pebble at the root already solves.
    n = 1+2*branches+len(masks)
    best = 0
    for t in product(range(4),repeat=len(masks)):
        c = 0
        for j in range(branches):
            incoming = sum(x for x,m in zip(t,masks) if m>>j & 1)
            if incoming > 3:
                break
            c += max(a+(b+1)//2 for a in (0,1) for b in range(4)
                     if a+(b+incoming)//2 <= 1)
        else:
            best = max(best,c+sum(t)+len(masks))
    private = len({m for m in masks if m.bit_count()==1})
    assert best == n-1+private
    return private < min(x.bit_count() for x in range(1<<branches) if all(x&m for m in masks))


def audit():
    checked = strict = 0
    for h in range(1,5):
        for size in range(1,4):
            for masks in combinations_with_replacement(range(1,1<<h),size):
                strict += direct(h,masks)
                checked += 1
    print(checked,strict)


if __name__ == '__main__':
    audit()
