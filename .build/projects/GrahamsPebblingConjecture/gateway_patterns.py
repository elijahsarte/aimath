"""Exact finite routing tests for two or three far donors."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter


def sends(groups,excess,deficit):
    # A pair of donors can pool two payments at a common gateway.
    # A single donor can instead fill a gateway and pay once.
    k=len(groups)
    if k==3:
        for i in range(k):
            others=[g for j,g in enumerate(groups) if j!=i]
            for u in groups[i]:
                if excess[i]>deficit[u] and (others[0]&others[1])-{u}:
                    return 'pair and single'
    # Assign two different donors as payers. Withdraw any other
    # available pairs, checking the two-bin capacity inequalities.
    for i,j in combinations(range(k),2):
        supply=[e-int(h in (i,j)) for h,e in enumerate(excess)]
        for u,v in product(groups[i],groups[j]):
            if u==v:
                continue
            a=b=both=0
            for g,x in zip(groups,supply,strict=True):
                if u in g and v in g:
                    both+=x
                elif u in g:
                    a+=x
                elif v in g:
                    b+=x
            if max(0,deficit[u]-a)+max(0,deficit[v]-b)<=both:
                return 'two payments'
    raise ValueError((groups,excess,deficit))


def check():
    counts=Counter()
    for n in range(2,6):
        choices=[frozenset(c) for d in range(2,n+1) for c in combinations(range(n),d)]
        deficits=list(product(range(4),repeat=n))
        for k in (2,3):
            for groups in combinations_with_replacement(choices,k):
                if len(set.union(set(),*groups))!=n or any(not a&b for a,b in combinations(groups,2)):
                    continue
                counts['systems']+=1
                for excess in product(range(1,5),repeat=k):
                    for deficit in deficits:
                        # Monotonicity allows testing just the tight boundary.
                        if sum(excess)!=sum(deficit)+2:
                            continue
                        counts[sends(groups,excess,deficit)]+=1
    print(counts)


if __name__=='__main__':
    check()
