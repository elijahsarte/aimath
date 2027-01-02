"""OpenAI Codex. Exceptional high-center stars and small residual orders."""
from collections import Counter
from itertools import combinations


def audit():
    c = Counter()
    for k in (8, 9, 10):
        n = k+1
        # Original fan, j>0, with all inequalities tight. Each earlier
        # vertex needs two further missing neighbors in the earlier set.
        for t in range(3,k):
            for s in range(1,t+1):
                for j in range(1,k+1):
                    if t+s+j != k or t*j-min(j,t) > 2*j:
                        continue
                    assert t == 3 and j <= 3
                    if j >= 3:
                        assert (k, s) in ((8, 2), (9, 3))
                        edges = set(combinations(range(4), 2)) | {(4,i) for i in range(5,5+s)}
                        assert len(edges) == k and 5+s <= n
                        assert all(e in edges for e in combinations(range(3), 2))
                        if k == 9:
                            assert all(sum(v in e for e in edges) == 1 for v in (5,6,7))
                        c['stars'] += 1
                    # If z is among j, it sees the center. Otherwise
                    # z and B supply four ends outside the j vertices.
                    assert t*j-(j-1)+2 > 2*(j+1)
                    assert t*j-j+4 > 2*(j+1)
                    c['budgets'] += 1
        for j in range(k):
            if 3*j+6 <= 2*k:
                assert k-2-j >= 3
                c['marked'] += 1
        for leaves in range(2,5):
            for F in (k-1,k):
                E = 2*F-2*n+leaves
                if E < 0:
                    continue
                left = n-2-E-1
                assert left >= 4
                if leaves > 2:
                    # A remaining leaf has ordinary degree at least left-2.
                    for small in range(1, left//2+1):
                        if left-small <= 2:
                            assert small == left-small == 2
                            assert left-2 > small-1
                else:
                    assert left > 4 and F == k
                    assert F-4 > 0 and 2*F-k-2 > 0
                c['low'] += 1
        if k == 9:
            assert (n-7+1)//2 == 2 and k//2 < k-4
            assert k-8 > 0
        if k == 8:
            assert k-5 >= 3 and k-4 >= 4
    return c


if __name__ == '__main__':
    assert __debug__
    print(audit())
