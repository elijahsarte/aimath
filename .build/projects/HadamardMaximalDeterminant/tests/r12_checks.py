"""Independent exact checks for the two complementary R12 determinant bounds."""
from math import isqrt
from itertools import product

def verify(root,bareiss,dot,rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    scale=2**22
    m=92; t=333; q=50; cap=22*23**3-23*q
    factor=m**22*(m+23)
    T=[[m*(i==j)+1 for j in range(23)] for i in range(23)]
    ck(bareiss(T)==factor)
    low_num=(m*m*529+(2*m+23)*t)**23
    low_den=23**23*factor**2*scale**2
    hi_num=23**3*cap**22
    hi_den=22**22*23**46*scale**2
    low=isqrt(low_num//low_den); high=isqrt(hi_num//hi_den)
    ck(low==1038971305);ck(high==1039062520)
    ck(low_den*low**2<=low_num<low_den*(low+1)**2)
    ck(hi_den*high**2<=hi_num<hi_den*(high+1)**2)
    for x in range(-23,24): ck(x%4!=3 or 2*x+3<=x*x)
    # Exhaust every scalar (possibly unrealizable) Gram column through a DP on sums and energies.
    states={(0,0)}
    values=[x for x in range(-23,24) if x%4==3]
    for _ in range(22):
        states={(s+x,e+x*x) for s,e in states for x in values if e+x*x<=49}
    for s,e in states: ck(23+s<=14)
    for _ in range(80):
        A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
        B=[[v*(-1 if r.count(-1)%2 else 1) for v in r] for r in A]
        G=[[dot(u,v) for v in B] for u in B]
        S=sum(map(sum,G)); E=[sum(G[i][j]**2 for i in range(23)) for j in range(23)]
        col=[sum(r[j] for r in B) for j in range(23)]
        Z=[[m*v+col[j] for j,v in enumerate(r)] for r in B]
        ck(S==sum(v*v for v in col));ck(sum(dot(r,r) for r in Z)==m*m*529+(2*m+23)*S)
        ck(bareiss(Z)==factor*bareiss(B));ck(bareiss(A)**2==bareiss(B)**2)
        ck(all(G[i][j]%4==3 for i,j in product(range(23),repeat=2)))
        ck(max(E)>=579 or S<=333)
        if S<=333:ck(abs(bareiss(B))<=scale*low)
        for j in range(23):
            if E[j]>=579:
                ck(22*23**3-23*(E[j]-529)<=cap)
                ck(abs(bareiss(B))<=scale*high)
        ck(abs(bareiss(A))<=scale*high)
    print(f'R12 complementary energy bound target: {scale*high}; normalized {high} (Lean proof pending host verification)')
    return count
