"""OpenAI Codex. Exact local transfer bounds. No graph sufficiency assumed."""
from itertools import product

def verify():
    count = 0
    for H in range(1, 51):
        for marked in (False, True):
            limit = 2*H-1-int(marked)
            sharp = False
            for s,a in product(range(2), repeat=2):
                if marked and a:
                    continue
                h = max(6, 2*H+3+1-s+(0 if marked else 1-a))
                for length in range(1,limit+2):
                    incoming = 3-s if marked else 2-s
                    cost = s+2*incoming+2+length
                    if not marked:
                        cost += a+2*(1-a)
                    assert cost == 8+length-s-a
                    if length <= limit:
                        assert cost <= h+2
                    else:
                        sharp |= cost > h+2
                    count += 1
            assert sharp
    for s,a,t,b in product(range(2),repeat=4):
        assert min(9-s-a,9-t-b) <= max(6,7-s-a-t-b)+2
    return count

if __name__ == '__main__':
    assert __debug__
    print(verify())
