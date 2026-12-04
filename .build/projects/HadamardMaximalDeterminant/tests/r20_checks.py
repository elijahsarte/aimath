"""Exact arithmetic checks for the spectral variance bound; not Lean certification."""
from fractions import Fraction as Q
from math import isqrt

def verify(root, bareiss, dot, rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    low=Q(23**23)*(1-Q(99,23*1127))**46
    high=40*Q(489,22)**22
    for b,expected in [(low,997670379),(high,986547618)]:
        ck((2**22*expected)**2 <= b < (2**22*(expected+1))**2)
        ck(isqrt(b.numerator//(b.denominator*2**44))==expected)
    ck(Q(506)/(2*Q(529*49,9))==Q(99,1127))
    ck(Q(40,23) < Q(16,9))
    ck(Q(529)-Q(391,880)*40==23*Q(489,22))
    ck(Q(880,489)*Q(489,22)**23==high)
    # Check the exact polynomial identity behind the square-root variance loss
    # on a rational grid, avoiding approximate numerical roots altogether.
    for d in range(1,65):
        for a in range(4*d//3+1):
            y=Q(a,d);x=23*y*y
            ck((x-23)**2==529*(y-1)**2*(y+1)**2)
            ck((x-23)**2<=Q(529*49,9)*(y-1)**2)
    for _ in range(48):
        A=[[rng.choice((-1,1)) for _ in range(23)] for _ in range(23)]
        G=[[dot(a,b) for b in A] for a in A]
        ck(sum(G[i][i] for i in range(23))==529)
        ck(all(G[i][j]%2==1 for i in range(23) for j in range(23)))
        tr2=sum(G[i][j]*G[j][i] for i in range(23) for j in range(23))
        ck(tr2==sum(g*g for row in G for g in row))
        ck(tr2-23**3>=506)
        ck(bareiss(A)**2<=max(low,high))
    print('R20: exact rational spectral ceilings 997670379 and 986547618 normalized; full unrestricted variance target 997670379 (Lean pending)')
    return count
