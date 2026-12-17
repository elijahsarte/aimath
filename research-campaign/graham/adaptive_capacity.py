"""OpenAI Codex. Exact depth-three capacity with all inward choices."""
from itertools import product, combinations_with_replacement
from functools import lru_cache


@lru_cache(None)
def assignments(mask, number):
    if number == 0:
        return ((0,0,0),)
    return tuple(tuple(seq.count(i) for i in range(3)) for seq in
                 combinations_with_replacement([i for i in range(3) if mask>>i&1],number))


@lru_cache(None)
def best(ways, supply):
    # Exhaust the three gateway stocks. Maximize first-layer stock
    # simultaneously subject to failure under every assignment.
    high = -1
    for own in product(range(4),repeat=3):
        blocked = 0
        for arrivals in supply:
            used = 0
            for b,t,mask in zip(own,arrivals,ways):
                if b+t>=4 or (b+t>=2 and mask&used):
                    break
                if b+t>=2:
                    used |= mask
            else:
                blocked |= used
                continue
            break
        else:
            high = max(high,sum((b+1)//2 for b in own)-blocked.bit_count())
    return high


def audit():
    total = strict = 0
    for ways in combinations_with_replacement(range(1,4),3):
        for leaves in combinations_with_replacement(range(1,8),2):
            reach = []
            for m in leaves:
                choices = 0
                for j,w in enumerate(ways):
                    if m>>j&1:
                        choices |= w
                reach.append(choices)
            k = len({x for x,m in zip(reach,leaves) if x.bit_count()==m.bit_count()==1})
            high = 0
            for x,y in product(range(4),repeat=2):
                supply = tuple(sorted(set(tuple(i+j for i,j in zip(a,b))
                    for a in assignments(leaves[0],x) for b in assignments(leaves[1],y))))
                if any(max(t)>=4 for t in supply):
                    continue
                z = best(ways,supply)
                if z >= 0:
                    high = max(high,z+x+y)
            assert high == 3+k,(ways,leaves,k,high)
            total += 1
            if any(m==3 for m in reach):
                strict += 1
    print(total,strict)


if __name__ == '__main__':
    audit()
