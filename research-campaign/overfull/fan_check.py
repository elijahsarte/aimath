"""Check the numerical consequences of the critical fan inequalities."""
from cyclic import partitions


def survives(t, k, m):
    # Every saturated vertex is among the possible ones. Treat all
    # possibilities as saturated to weaken the inequalities.
    potential = [a >= k-t+1 for a in m]
    h = sum(potential)
    possible = [set() for _ in m]
    for u in range(t):
        for v in range(u):
            if m[u]+m[v] >= k:  # a present edge makes an overfull triangle
                continue
            other = h-potential[u]-potential[v]
            if m[u]+m[v] >= k-t+2-other:
                possible[u].add(v)
                possible[v].add(u)
    while True:
        if any(not s for s in possible):
            return False
        sat = [len(s)+a >= k for s,a in zip(possible,m)]
        h = sum(sat)
        delete = []
        for u, nbr in enumerate(possible):
            for v in nbr:
                other = sum(sat[w] for w in possible[v] if w != u)
                if m[u]+m[v]+len(nbr)+other < k+1:
                    delete.append((u,v))
        if not delete:
            return True
        for u,v in delete:
            possible[u].discard(v)
            possible[v].discard(u)


if __name__ == '__main__':
    count = remaining = 0
    first = {}
    for t in range(2,17):
        for k in range(t+1,21):
            for c in range(k+1):
                for m in partitions(c,t,k):
                    count += 1
                    if survives(t,k,m):
                        q = k-t
                        if q >= 2:
                            assert k >= (q+1)*(q+2) and m[q+1] >= q+1 and m[-2] == 0
                        remaining += 1
                        first.setdefault(k-t, (t,k,m))
    print(count, remaining, first)
