"""OpenAI Codex. Direct maximization with every first-neighbor choice available."""
from itertools import combinations_with_replacement, product


def direct(size, parents):
    # Each active gateway has one depth-three leaf. Any additional leaves
    # could be replaced by one moving leaf and occupied singletons.
    best = -1
    for states in product(*[range(4 if active else 2) for _,active in parents]):
        # States encode incoming count when active, otherwise the output.
        choices = []
        for (mask,active),state in zip(parents,states):
            if active:
                # At most three pebbles after receiving, or two emissions solve.
                choices.append([(state+x,(x+1)//2+state+1) for x in range(4-state)])
            else:
                choices.append([(2*state+1,state+1)])
        for profile in product(*choices):
            used = 0
            for (mask,_),(stock,_) in zip(parents,profile):
                if stock >= 2:
                    if mask & used:
                        break
                    used |= mask
            else:
                # First neighbors outside the used set can each keep one.
                best = max(best,size-used.bit_count()+sum(w for _,w in profile))
    return best


def audit():
    total = strict = 0
    for size in range(1,5):
        types = list(product(range(1,1<<size),(False,True)))
        for m in range(1,4):
            for parents in combinations_with_replacement(types,m):
                k = len({mask for mask,active in parents if active and mask.bit_count()==1})
                active = [mask for mask,a in parents if a]
                tree = min(x.bit_count() for x in range(1<<size) if all(x&b for b in active))
                n = 1+size+m+len(active)
                assert direct(size,parents) == n-1+k
                total += 1
                strict += k < tree
    return total,strict


if __name__ == '__main__':
    print(audit())
