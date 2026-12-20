"""OpenAI Codex. Tightest fan and special-edge budgets at k=n-2."""
from collections import Counter


def audit():
    c = Counter()
    for n in range(9, 85):
        k = n-2
        for f in range((n+1)//2, n):
            if n%2 and f != n-1:
                continue
            if not n%2:
                ports = f-n//2
                for t in range(1,f+1):
                    if f-t < k//2:
                        continue
                    assert 0 <= t-1 <= ports
                    assert 2*f-n == 2*ports
                    c['special'] += 1
            for h in range(n+1):
                excess = 2*f-2*n+h
                if excess < 0:
                    continue
                assert h >= 2 and (h != 2 or excess == 0)
                c['leaves'] += 1
            for j in range(k):
                if 4*j+8 <= 2*f:
                    assert k-2-j >= 3
                    c['marked'] += 1
            for t in range(4,k+2):
                for s in range(1,min(t,f-t)+1):
                    j = 2*(f-t-s)//(t-1)
                    assert k+2 > t+s+j
                    if k+1 <= t+s+j:
                        assert not j and f == t+s == k+1
                        c['cover'] += 1
                    c['high'] += 1
        for r in range(2,n):
            core = n-r+(1 if n%2 else 2)
            twice = k*(core-r)+r*(r-1)
            assert twice%2 == 0
            assert core-2*(twice//(2*k)) <= r
            for l in range(1,n-r+1):
                for t in (1,2,3):
                    if r >= 3 or t <= 2:
                        assert r+1+max(0,l-2) > l-1+(t-1)
                        c['low'] += 1
    return c


if __name__ == '__main__':
    assert __debug__
    print(audit())
