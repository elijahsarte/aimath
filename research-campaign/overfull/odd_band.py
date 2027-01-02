"""OpenAI Codex. Check star reservations, tight sizes and small deficits."""
from collections import Counter
from odd_minus import partitions, pairing


def audit():
    counts = Counter()
    for n in range(15,152,2):
        k = n-2
        for s in range(4,n-4,2):
            assert s*(s-1)+2*k <= k*s
            counts['odd'] += 1
        for d in range(1,(n-9)//9+1):
            if n < 8*d+14:
                continue
            for h in (0,1):
                e = 2*d+h
                assert h+3*e+4*(d+1) < n+d
                assert k-(e+1)-(e+3) >= e+4
                counts['pair'] += 1
            for t in range(4,n):
                # Largest unprocessed center, after the largest star.
                s = min(t,n+d-t)
                jmax = 2*(n+d-t-s)//(t-1)
                if t+s+jmax >= n-1:
                    assert t+s >= n-1 and 2*t+s-2 > n+d
                counts['ord'] += 1
            for u in range(3, min(2*d+2,k-d)+1):
                for m in range(d+1):
                    assert u+d >= m+1
                    assert u+d-m-2 >= d+1-m
                    counts['colors'] += 1
    for L in range(2,12):
        for ds in partitions(2*L,L-1):
            pairs = pairing(ds,False)
            assert len(ds) >= 3
            for center in range(-1,len(ds)):
                # Colors absent at every deficient port. Give the
                # center's own temporary edges their first m colors.
                domain = set(range(L-1+len(ds)))
                reserved = [e for e in pairs if center in e]
                other = [e for e in pairs if center not in e]
                m = len(reserved)
                for step,(i,j) in enumerate(other):
                    # Worst case: previously used colors, plus two more
                    # lost to ordinary edges to the center.
                    assert len(domain-set(range(m+step+2))) >= 1
                    counts['greedy'] += 1
                assert m == (ds[center] if center >= 0 else 0)
                counts['stars'] += 1
    return counts


if __name__ == '__main__':
    assert __debug__
    print(audit())
