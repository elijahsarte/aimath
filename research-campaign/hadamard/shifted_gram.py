"""Order 23. Exact candidate exclusions with shifted Gram blocks and Schur losses."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from large_graph import RECORD, forest, book

@lru_cache(None)
def complement(m):
    # Twice the shifted matrix has diagonal 47 and off-diagonal 8X-1.
    scale = 10**6
    best = 0
    count = 0
    for s in range(-3*m*(m-1)//2, 4*m*(m-1)//2+1):
        raw = 24*m - m*m + 8*s
        if raw <= 0:
            continue
        count += 1
        t2 = F(1) + F(128*abs(s)-32*s, m*(m-1))
        t = F(isqrt(t2.numerator*scale**2//t2.denominator),scale)
        assert 0 < t < 47 and t*t <= t2 < (t+F(1,scale))**2
        bound = (47+(m-1)*t)*(47-t)**(m-1)*F(2*raw,2*raw+m*m)/2**m
        best = max(best, bound)
    assert count
    return best

def certify(name,b,m,blocks=()):
    # b is the squared volume cap with all m complement rows charged 23.
    c = b / F(23**m)
    lam = next(l for l in range(23,23*m) if
               c*l*F(23*m-l,m-1)**(m-1) < RECORD**2)
    penalty = F(1)
    for odd in blocks:
        assert odd in (5,7,17)
        penalty *= 1-F(m,odd*lam)
    bound = c*complement(m)*penalty
    ceiling = isqrt(bound.numerator//bound.denominator)//2**22
    print(name,m,lam,ceiling)
    assert 0 < bound < RECORD**2

if __name__ == '__main__':
    certify('15',forest(15,1),21)
    certify('13',forest(13,1),21,(5,))
    certify('11 matching',forest(11,2),19,(17,17))
    certify('11 shared',forest(11,2),20)
    for m in (15,16,17,18):
        blocks = {15:4,16:2,17:0,18:0}[m]
        certify('9 forest',forest(9,4),m,(7,)*blocks)
        certify('mixed forest',forest(9,3)*(1-F(121,529)),m)
    for m in (18,19):
        certify('triangle + edge',book(11,9,1,3,0),m)
    certify('square',max(book(h,9,2,3,0) for h in range(1,12,2)),19)
