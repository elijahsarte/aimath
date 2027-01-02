"""OpenAI Codex. Verify the geometric hypotheses at all roots, plus exceptional cuts."""
from itertools import combinations
from detour_profiles import example
from prism_prices import compositions


def close(adj,r):
    n = len(adj)
    cuts = exceptions = tests = 0
    for k in range(5):
        for d in combinations(set(range(n))-{r},k):
            cuts += 1
            holes = set(d)|{r}
            seen = {r}
            for _ in range(max(3,k+2)):
                seen |= set.union(*(adj[j] for j in seen))-set(d)
            if len(seen)==n-k:
                continue
            assert k==4
            exceptions += 1
            outside = sorted(set(range(n))-set(d)-seen)
            # A pair inside seen has an occupied route of length at most six.
            # Only the six-pair distributions outside seen are left.
            for counts in compositions(len(outside),6):
                c = [int(i not in holes) for i in range(n)]
                for i,count in zip(outside,counts):
                    c[i]+=2*count
                assert sum(c)==n+7
                tests+=1
                assert route(adj,r,c,7), (r,d,c)
    return cuts,exceptions,tests


def route(adj,r,c,limit):
    # Search for a single ancestry tree of cost <= limit by allowing
    # at most limit-1 moves. Every contributing move reduces mass by one.
    if c[r]:
        return True
    if limit<=1:
        return False
    for i,x in enumerate(c):
        if x<2:
            continue
        for j in sorted(adj[i],key=lambda j:(j!=r,r not in adj[j],-c[j])):
            a=c.copy()
            a[i]-=2
            a[j]+=1
            if route(adj,r,a,limit-1):
                return True
    return False


if __name__=='__main__':
    for q in (5,4):
        adj=example(2,q-2)
        for r in (0,1,3,2*q+1):
            print(q,r,close(adj,r),flush=True)
