"""OpenAI Codex. Price outside endpoints using all sender subsets and return stubs."""
from triangle_local_graph import (patterns, contains, cap, events, check, exp_lower,
                                  Counter, combinations, product, cache, collision)
from functools import lru_cache


@cache
def subsets(labels):
    return [(idx,tuple(Counter(labels[i] for i in idx).items()))
            for k in range(1,len(labels)+1)
            for idx in combinations(range(len(labels)),k)]


@lru_cache(maxsize=60000)
def price(demand, targets):
    # demand sorted by sender type and positive residual count
    labels = tuple(i for i,n in demand)
    excess = [0]*len(labels)
    for idx, mult in subsets(labels):
        count = sum(demand[i][1] for i in idx)
        caps = [sum(min(q,r.count(i)) for i,q in mult) for r in targets]
        if count > sum(caps):
            return None
        for j in range(1,len(idx)):
            excess[j] = max(excess[j], count-sum(min(c,j) for c in caps))
    assert sum(excess) >= collision(sum(n for i,n in demand),len(targets))
    return sum(excess)


@lru_cache(maxsize=40000)
def local(pool, center, labels, options):
    choices = []
    for b, vertices in options:
        choices.append(set(combinations(vertices,labels.count(b))))
    assert all(choices)
    best = {}
    for selected in product(*choices):
        lists = sum(selected, ())
        available = list(map(list,pool))
        for b,r in zip(labels,lists):
            available[b].remove(tuple(sorted((*r,center))))
        available = tuple(map(tuple,available))
        targets = sorted(set(sum(lists,())))
        for t,inside,use in patterns(labels):
            if inside >= best.get(t,1000):
                continue
            if not all(contains(r,s) for r,s in zip(lists,use)):
                continue
            f = inside
            for b in targets:
                demand = tuple(sorted((a,n) for a,r,s in zip(labels,lists,use)
                                      if (n := r.count(b)-s.count(b))))
                if demand:
                    extra = price(demand,available[b])
                    if extra is None:
                        break
                    f += extra
            else:
                best[t] = min(f,best.get(t,1000))
    return tuple(sorted(best.items()))


def records(K,row):
    types = tuple(x[0] for x in K)
    classes = [i for i,m in enumerate(types) for _ in range(m)]
    pools = [[] for _ in K]
    for i,r in zip(classes,row,strict=True):
        pools[i].append(tuple(sorted(r)))
    pools = tuple(tuple(sorted(p)) for p in pools)
    for a,r in zip(classes,row):
        labels = tuple(sorted(r))
        pool = list(pools)
        sub = list(pool[a])
        sub.remove(labels)
        pool[a] = tuple(sub)
        options = []
        for b in sorted(set(labels)):
            spectra = []
            for lst in pool[b]:
                if a in lst:
                    s = list(lst)
                    s.remove(a)
                    spectra.append(tuple(s))
            options.append((b,tuple(sorted(spectra))))
        j = local(tuple(pool),a,labels,tuple(options))
        if not j:
            return
        yield len(r),sum(K[b][1] for b in r),j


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
        assert count['adaptive'] >= {9:6055,14:3866}[i]
        print(price.cache_info(),local.cache_info(),flush=True)
