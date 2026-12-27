from itertools import combinations, combinations_with_replacement
from saturated import saturated
from overfull_checks import verify_coloring


def color(edges, d):
    adj = [0]*12
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    palette = {}

    def solve(k):
        if not k:
            return True
        size = sum(a.bit_count() for a in adj)//2
        if any(size-a.bit_count() > 5*k for a in adj):
            return False

        def matching(mask, used):
            if used + mask.bit_count()//2 < size-6*(k-1):
                return False
            if not mask:
                return solve(k-1)
            i = min((j for j in range(12) if mask >> j & 1),
                    key=lambda j: (adj[j].bit_count() < k, (adj[j] & mask).bit_count()))
            rest = mask ^ (1 << i)
            choices = adj[i] & rest
            while choices:
                bit = choices & -choices
                choices ^= bit
                j = bit.bit_length()-1
                adj[i] ^= bit
                adj[j] ^= 1 << i
                if matching(rest ^ bit, used+1):
                    palette[min(i,j), max(i,j)] = k-1
                    return True
                adj[i] ^= bit
                adj[j] ^= 1 << i
            return adj[i].bit_count() < k and matching(rest, used)
        mask = 4095
        if size < 6*k:
            v = min(range(12), key=lambda j: adj[j].bit_count())
            mask ^= 1 << v
        return matching(mask, 0)

    assert solve(d)
    assert verify_coloring(12, edges, d, tuple(palette[e] for e in edges))


def overfull_nine(edges, low):
    degree = low+(8,)*(12-len(low))
    need = len(edges)-32
    if sum(degree[:3])-3 >= need:
        return False
    present = set(edges)
    for i, j, k in combinations(range(12), 3):
        removed = degree[i]+degree[j]+degree[k]
        if removed-3 < need:
            removed -= ((i,j) in present)+((j,k) in present)+((i,k) in present)
            if removed < need:
                return True
    return False


def scan(d):
    count = rejected = 0
    for l in range(d+1):
        for low in combinations_with_replacement(range(max(0, l-1), d), l):
            for edges in saturated(12, d, low):
                if (len(edges)-min(low, default=d) > 5*d or
                        (d == 8 and overfull_nine(edges, low))):
                    rejected += 1
                    continue
                color(edges, d)
                count += 1
    return count, rejected


if __name__ == "__main__":
    for d in (11, 10, 9, 8):
        print(d, scan(d), flush=True)
