"""OpenAI Codex. One simultaneous graph on all neighbors of each center."""
from triangle_incidence import cache, Counter, exp_lower, check, collision, bounds
from itertools import combinations, product


@cache
def patterns(labels):
    pairs = list(combinations(range(len(labels)), 2))
    out = []
    for mask in range(1 << len(pairs)):
        use = [[] for _ in labels]
        for j,(a,b) in enumerate(pairs):
            if mask >> j & 1:
                use[a].append(labels[b])
                use[b].append(labels[a])
        out.append((mask.bit_count(),sum(len(r)*(len(r)-1)//2 for r in use),
                    tuple(tuple(sorted(r)) for r in use)))
    return out


@cache
def local(types, center, labels, options):
    # Each entry of options is the multiset of possible remaining stubs
    # for one neighbor type after consuming its edge to the center.
    sizes = list(types)
    sizes[center] -= 1
    for b in labels:
        sizes[b] -= 1
    assert min(sizes) >= 0
    choices = []
    for b, vertices in options:
        choices.append(set(combinations(vertices,labels.count(b))))
    assert all(choices)
    best = {}
    for selected in product(*choices):
        lists = sum(selected, ())
        outside = [0]*len(types)
        for r in lists:
            for b in r:
                outside[b] += 1
        for t,inside,use in patterns(labels):
            if inside >= best.get(t,1000):
                continue
            if not all(contains(r,s) for r,s in zip(lists,use)):
                continue
            counts = outside.copy()
            for r in use:
                for b in r:
                    counts[b] -= 1
            if any(n > m*len(labels) for n,m in zip(counts,sizes)):
                continue
            f = inside+sum(collision(n,m) for n,m in zip(counts,sizes))
            best[t] = min(f,best.get(t,1000))
    return tuple(sorted(best.items()))


@cache
def contains(r,s):
    return all(r.count(b) >= s.count(b) for b in set(s))


def records(K,row):
    types = tuple(x[0] for x in K)
    classes = [i for i,m in enumerate(types) for _ in range(m)]
    for v,(a,r) in enumerate(zip(classes,row,strict=True)):
        labels = tuple(sorted(r))
        options = []
        for b in sorted(set(labels)):
            spectra = []
            for u,(i,lst) in enumerate(zip(classes,row)):
                if u==v or i!=b or a not in lst:
                    continue
                s = list(lst)
                s.remove(a)
                spectra.append(tuple(sorted(s)))
            options.append((b,tuple(sorted(spectra))))
        j = local(types,a,labels,tuple(options))
        if not j:
            return
        yield len(r),sum(K[b][1] for b in r),j


@cache
def cap(d,h,choices,k,mu,la):
    return max(min(x+(g+mu)*f for x,g in bounds(d,h,t,k) if d<=1 or g<=-mu)-t*la
               for t,f in choices)


events = Counter()


def constrained(K,row,F,k):
    groups = Counter(records(K,row))
    if sum(groups.values()) < len(row):
        # Incompatible list. Its determinant correction never exceeds one.
        events['no graph'] += 1
        return 1
    events['tested'] += 1
    budgets = []
    for m in ((0,220,260,288,310) if F else (0,)):
        mu = m*10**6
        lo, hi = 2800, 3800
        def test(t):
            la = t*10**6
            return sum(w*cap(d,h,r,k,mu,la) for (d,h,r),w in groups.items())+15*la-4*F*mu
        while hi > lo:
            mid = (lo+hi)//2
            if test(mid) < test(mid+1):
                hi = mid
            else:
                lo = mid+1
        budgets.append(test(lo))
    return exp_lower(min(budgets))


if __name__ == '__main__':
    assert __debug__
    for i in (9,14):
        events.clear()
        count = check(i,constrained)
        assert sum(events.values()) == count['all']
        print(i,events,flush=True)
        assert count['adaptive'] >= {9:5462,14:3866}[i]
        print(local.cache_info(),flush=True)
