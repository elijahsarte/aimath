"""OpenAI Codex. Verify fan budgets, closed neighborhoods and Hall selection."""
from itertools import product, permutations, combinations
from collections import Counter


def check():
    count = Counter()
    for n in range(12, 125):
        for d in range((n-12)//2+1):
            k = n-2
            if n%2 == 0:
                c = n//2+d
                assert k-c >= 2
            count['leaf sizes'] += 1
            assert k-2-(2*d+3) >= 4
            assert k-2-(2*(n+d)-8)//4 >= 3
            for t in range(4,n):
                for s in range(1,min(t,n+d+2-2*t)+1):
                    j = (2*(n+d-t-s))//(t-1)
                    assert j>=0 and t+s+j < n-1
                    count['later stars'] += 1
            if n < 6*d+12:
                continue
            for h in (0,1):
                e = 2*d+h
                assert n-2-e-4 >= 5
                if n%2:
                    assert 3*(n-h-e-2*(d+1)) > n
                    c = k
                else:
                    assert 3*(n-h-e) > 2*n
                if not h:
                    assert c-4-2*e >= 1
                for t in range(1,e+3):
                    s = e+2-max(0,t-2)
                    assert k-s+1-(e+3) >= t+2
                    count['window'] += 1

    # Enumerate all possible special endpoints of each nonfree color
    # on a set of m ordinary neighbors, using m as an outside label.
    for m in range(2,6):
        pairs = [(a,b) for a,b in product(range(m+1),repeat=2) if a!=b or a==m]
        for forbidden in product(pairs,repeat=m-2):
            assert any(all(v not in f for v,f in zip(p,forbidden))
                       for p in permutations(range(m),m-2))
            count['Hall assignments'] += 1

    # All degree-two marked centers on seven vertices. Only their two
    # incident omissions are needed, with consistency on pairs of centers.
    for m in (2,3,4):
        choices = [list(combinations([u for u in range(7) if u!=v],2)) for v in range(m)]
        for adj in product(*choices):
            if any((u in adj[v])!=(v in adj[u]) for u,v in combinations(range(m),2)):
                continue
            close = any(u in adj[v] or set(adj[u]).intersection(adj[v])
                        for u,v in combinations(range(m),2))
            assert close or 3*m <= 7
            count['neighborhoods'] += 1
    return count


if __name__ == '__main__':
    assert __debug__
    print(check())
