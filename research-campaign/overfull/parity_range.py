"""Arithmetic projection of the marked-core argument, no graph realizability claim."""
from math import comb

def bound(q, d):
    y = q*(q+2)
    return min(q*(q+1)**2, (y*(y+1)+2*(q+2)*(q+1))//(q+3-d))

def verify():
    checked = 0
    for q in range(2, 1001):
        r = q*(q+1)
        s = q+2
        for d in (0, 1):
            limit = bound(q, d)
            assert (q+1)*(q*q+2) <= limit < bound(q+1, 0)
            if d:
                assert limit == (q+1)*r
            k = limit - (limit-q-d)%2
            for trial in (k, k+2):
                t = trial-q
                h = t-r
                excess = h-s
                assert excess >= 0 and 2*s+s*(q-1)+excess == trial
                assert t%2 == d and trial <= 2*(q+r)*(q+r+1)
                average_floor = (comb(h, 2)+s*(q+1))//trial
                needed = (h+2-r)//2
                assert (trial <= (q+1)*r and average_floor >= needed) == (trial == k)
                checked += 1
    print(checked, 'parity endpoint checks')
    print([(q,bound(q,0),bound(q,1)) for q in range(2,11)])

if __name__ == '__main__':
    verify()
