"""OpenAI Codex. Exact base thresholds by support separation and true twins."""
from functools import lru_cache
from detour_profiles import example


def audit(q,r):
    adj = example(2,q-2)
    n = len(adj)
    full = (1<<n)-1
    masks = [sum(1<<i for i in a) for a in adj]
    twins = [range(3,q+1),range(q+3,2*q+1),range(2*q+1,n-1)]
    order = []
    for group in twins:
        rest = [i for i in group if i!=r]
        for a,b in zip(rest,rest[1:]):
            assert adj[a]-{b}==adj[b]-{a}
            order.append((a,b))

    def connected(S):
        A = S & masks[r]
        while True:
            B = A
            for i in range(n):
                if A>>i&1:
                    B |= masks[i]&S
            if A==B:
                return A
            A=B

    @lru_cache(maxsize=30000)
    def solve(c):
        if c[r]:
            return True
        S = sum(1<<i for i,x in enumerate(c) if x)
        A = connected(S)
        if any(x>=2 and A>>i&1 for i,x in enumerate(c)):
            return True
        for i,x in enumerate(c):
            if x>=2:
                for j in sorted(adj[i],key=lambda j:(not (masks[j]>>r & 1),-c[j])):
                    a=list(c)
                    a[i]-=2
                    a[j]+=1
                    if solve(tuple(a)):
                        return True
        return False

    tests=0
    for S in range(full+1):
        if S>>r&1 or any(S>>a&1 < S>>b&1 for a,b in order):
            continue
        outside = S & ~connected(S)
        sites = [i for i in range(n) if outside>>i&1]
        cap = [2**(2 if masks[i]&masks[r] else 3)-2 for i in sites]
        need = n-S.bit_count()
        if sum(cap)<need:
            continue
        row = [S>>i&1 for i in range(n)]
        def fill(k,left):
            if not left:
                if all(row[a]>=row[b] for a,b in order):
                    yield tuple(row)
                return
            if k==len(sites):
                return
            for v in range(max(0,left-sum(cap[k+1:])),min(cap[k],left)+1):
                row[sites[k]]=1+v
                yield from fill(k+1,left-v)
            row[sites[k]]=1
        for c in fill(0,need):
            assert sum(c)==n
            tests+=1
            if not solve(c):
                print('failure',q,r,c,flush=True)
                return False
    print('pass',q,r,tests,flush=True)
    return True


if __name__=='__main__':
    for q in (4,5):
        for r in (0,1,3,2*q+1):
            assert audit(q,r)
