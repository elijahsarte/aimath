"""OpenAI Codex. Replay the charge at the long cyclic interface."""
from itertools import product


def check(b):
    # Keep B_0 and A_0,A_1. Active B_i forces deficits at A_i,A_(i+1).
    # Each heavy must be assigned a distinct removed A. A_i works except i=1.
    tested = 0
    for mask in range(0, 1 << b, 2):
        active = {i for i in range(1,b) if mask >> i & 1}
        near = {a for i in active for a in (i, (i+1) % b)} - {0,1}
        assert len(near) >= len(active)-1
        if not any((i+1) % b in active for i in active):
            charge = [2 if i == 1 else i for i in active]
            assert len(set(charge)) == len(charge) <= b//2
            assert set(charge) <= near
        tested += 1
    return tested


if __name__ == '__main__':
    print(sum(check(b) for b in range(4, 19)))
    total = 0
    for n, b, k in product(range(8, 121), range(14, 101), range(2, 8)):
        if n+b < 34 or n+2*b < 64:
            continue
        excess = (max(n-1+4*k, 7+8*k)-n)//2
        savings = b-1 if k >= 6 else b-2-(b//2 if k < 4 else 0)
        assert excess <= savings
        total += 1
    print(total)
