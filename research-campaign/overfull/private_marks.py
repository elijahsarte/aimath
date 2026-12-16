"""Exhaust local counting and detachment invariants."""
from itertools import product
cases=0
for q in range(2,16):
    for u in range(q+2,q+12):
        for p,w,c,d in product(range(10),repeat=4):
            h=u+p+w+min(c,d)
            k=2*u+u*(q-1)+2*p+2*w+c+d
            r=k-q-h
            assert r>=h+q and q*r>=k
            cases+=1
print(cases,'minimal budgets')
for r in range(1,101):
    for missing in range(r+1):
        for omit in (0,1):
            if omit*r>0 and missing==0: continue
            if omit==0 and missing==r: continue
            assert 0<=missing-omit<=r-1
print('aggregate omission invariant passed')
