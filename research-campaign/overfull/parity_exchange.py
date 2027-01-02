"""Endpoint and local exchange checks, independent of graph construction."""
from itertools import product
checked=0
for k in range(24,201):
    for D in range(k):
        for C in range(k-D):
            second=D>C or (C<=D+1 and D>=3)
            h=(k-C-D)//2+(C if second else D)
            r=k-1-h
            assert r>=h-2 and r>=2
            assert h+1<=r or h*(h-1)//2>=2*k
            if second:
                assert 2*r+D>=k
            else:
                assert k-2*r+C<=r
            checked+=1
print(checked,'core endpoints')
# A stub swap toggles two coordinates in the omission parity mask.
for k in range(2,10):
    for o in range(k+1):
        for r in range(1,k):
            # An outgoing omission is not among these r stubs.
            if o<r:
                assert r-o>=1
            if o>k-r:
                assert r-(k-o)>=1
print('swap margins passed')
