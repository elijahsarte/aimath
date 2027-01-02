"""OpenAI Codex. Two missing stars, outside ports, and an extra missing pair."""
from collections import Counter
from itertools import combinations


def audit():
    count = Counter()
    for n in range(20, 41, 2):
        k = n-1
        for g in range((n-3)//2+1):
            # Outside vertices in five classes. An additional missing
            # pair only distinguishes up to two members of each class.
            singles = n-3-2*g
            for left in range(singles+1):
                kind = [(0,)]*left + [(1,)]*(singles-left) + [(0,1)]*(g+1) + [()]*g
                stars = {(u,i) for i,c in enumerate(kind,2) for u in c}
                p = [0,0] + list(map(len, kind))
                t = [sum(u in c for c in kind) for u in (0,1)]
                assert sum(p) == len(stars) == sum(t) == k
                assert min(t) >= g+1
                seen = Counter()
                reps = []
                for i,c in enumerate(kind,2):
                    seen[c] += 1
                    if seen[c] <= 2:
                        reps.append(i)
                for a,b in combinations(reps,2):
                    if p[a] or p[b]:
                        v = a if p[a] else b
                        for u in kind[v-2]:
                            new = stars-{(u,v)} | {(a,b)}
                            deg = [0]*n
                            for i,j in new:
                                deg[i] += 1
                                deg[j] += 1
                            assert len(new) == k and all(x <= y for x,y in zip(p,deg))
                            # Every cover contains a tip of degree at least k/2.
                            for i in range(n):
                                if 2*deg[i] < k:
                                    continue
                                for j in range(n):
                                    if i == j or deg[i]+deg[j] != k or tuple(sorted((i,j))) in new:
                                        continue
                                    assert 0 < p[i]+p[j] < k
                                    count['new cover'] += 1
                            count['replace'] += 1
                    elif g == 2:
                        u,v = sorted((0,1), key=t.__getitem__)
                        y = t + [int(i == b) for i in range(2,n)]
                        y[u] -= 1
                        B = [i for i,c in enumerate(kind,2) if c == (v,)]
                        r = len(B)
                        assert r >= 7 and all(p[i] == 1 and y[i] == 0 for i in B)
                        assert sum(y) == k and k-2 > t[v] and k-4 > t[u]
                        degree = t+p[2:]
                        for i in range(n):
                            ordinary = k-degree[i]-int(i in (a,b))
                            assert ordinary+p[i]+y[i]+int(i in (u,a)) == k
                            if i not in B:
                                assert sum((i,j) not in stars for j in B) == (0 if i == v else r)
                        assert k-sum(p[i] for i in B) > 0
                        for l in range(1,n-r):
                            assert k-2+l-1 > l-1+t[v]
                            assert k-3+max(0,l-2) > l-1+t[u]
                            assert r+1+max(0,l-2) > l-1+2
                            count['fan'] += 3
                        count['temporary'] += 1
    return count


if __name__ == '__main__':
    assert __debug__
    print(audit())
