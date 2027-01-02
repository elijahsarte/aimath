"""Independent integer/rational checks. No claim of Lean verification."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import prod,isqrt
import json,random
ROOT=Path(__file__).resolve().parents[1]
checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def bareiss(a):
    a=[list(r) for r in a]; n=len(a); sign=1; prev=1
    if not n:return 1
    for k in range(n-1):
        p=next((i for i in range(k,n) if a[i][k]),None)
        if p is None:return 0
        if p!=k:a[p],a[k]=a[k],a[p];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=a[i][j]*pivot-a[i][k]*a[k][j]
                assert z%prev==0
                a[i][j]=z//prev
            a[i][k]=0
        prev=pivot
    return sign*a[-1][-1]

def partitions(n,lo=1):
    if n==0:yield ()
    for k in range(lo,n+1):
        for tail in partitions(n-k,k):yield (k,)+tail

def block(n,parts):
    return Q(n-3)**(n-len(parts))*prod(n-3+4*k for k in parts)*(1-sum(Q(k,n-3+4*k) for k in parts))

def dot(u,v):return sum(a*b for a,b in zip(u,v))

d=json.loads((ROOT/'data/order23.json').read_text()); A=d['matrix']; L=[list(map(Q,r)) for r in d['L']]; U=[list(map(Q,r)) for r in d['U']]; n=23
ck(len(A)==n and all(len(r)==n for r in A)); ck(all(x in (-1,1) for r in A for x in r))
for i in range(n):
    for j in range(n):
        ck(sum(L[i][k]*U[k][j] for k in range(n))==A[i][j]); ck(i>=j or L[i][j]==0); ck(i<=j or U[i][j]==0)
ck(prod(L[i][i] for i in range(n))==1); ck(prod(U[i][i] for i in range(n))==d['determinant'])
ck(bareiss(A)==2779447296000000); G=[[dot(u,v) for v in A] for u in A]; ck(bareiss(G)==d['determinant']**2)
ck(d['determinant']//2**22==662671875)
for i in range(n):
    ck(G[i][i]==23)
    for j in range(n):
        ck(G[i][j]%2==1)
        for k in range(n):ck(G[i][j]+G[i][k]-G[j][k]<=23)
# Exhaustive normalized 0/1 cores through order 4 (equivalent to sign orders 1..5).
for n,expected in enumerate([1,1,1,2,3]):
    best=0
    for bits in product((0,1),repeat=n*n):
        B=[bits[i*n:(i+1)*n] for i in range(n)]
        a=bareiss(B); S=[[1]*(n+1)]+[[1]+[1-2*x for x in r] for r in B]
        ck(bareiss(S)==(-2)**n*a); best=max(best,abs(a))
    ck(best==expected)
# Exact partition sweep: only the Ehlich template family, not all realizable Gram matrices.
P=list(partitions(23)); values=[(block(23,p),p) for p in P]; vmax,pmax=max(values)
ck(len(P)==1255); ck(pmax==(3,4,4,4,4,4)); ck(vmax==2**44*3**2*5**12*675**2*505)
upper=isqrt(vmax.numerator//vmax.denominator)//2**22
ck(upper==711034613)
# Five-vector cut is sharp on 3 versus 2 signs; check all sign patterns.
for xs in product((-1,1),repeat=5):
    ck(sum(xs[i]*xs[j] for i in range(5) for j in range(i+1,5))>=-2)
for i in range(23):
    for j in range(i+1,23):
        u=A[i]; v=A[j]
        un=[-a for a in u] if u.count(-1)%2 else u
        vn=[-a for a in v] if v.count(-1)%2 else v
        ck(un.count(-1)%2==0 and vn.count(-1)%2==0)
        ck(dot(un,vn)%4==23%4)
normalized=[[-a for a in u] if u.count(-1)%2 else u for u in A]
ck(bareiss(normalized)**2==d['determinant']**2)
for n in range(-101,102):
    if n%4==3:ck((2*n-1)%8==5 and 5 not in {r*r%8 for r in range(8)})
# Quantitative two-row principal-minor restrictions, exhaustively through length 8.
for k in range(1,9):
    rows = list(product((-1,1), repeat=k))
    for u in rows:
        for v in rows:
            d_uv=dot(u,v)
            if k%2==1: ck(k*k-d_uv*d_uv<=k*k-1)
            if k%4==2 and u.count(-1)%2==v.count(-1)%2:
                ck(k*k-d_uv*d_uv<=k*k-4)
seed=[[1,1],[1,-1]]
ck(all(dot(u,v)==(2 if i==j else 0) for i,u in enumerate(seed) for j,v in enumerate(seed)))
# General row-difference factorization, checked independently on all 3x3
# sign matrices and deterministic random cases up to order 12.
rng=random.Random(4223)
for size in range(1,13):
    cases=(product((-1,1),repeat=size*size) if size<=3 else
           (tuple(rng.choice((-1,1)) for _ in range(size*size)) for _ in range(50)))
    for bits in cases:
        M=[bits[i*size:(i+1)*size] for i in range(size)]
        C=[list(M[0])]+[[(a-b)//2 for a,b in zip(row,M[0])] for row in M[1:]]
        ck(bareiss(M)==2**(size-1)*bareiss(C))
        ck(abs(bareiss(M))%2**(size-1)==0)
# Full exact scalar template family square sieve; no analytic bridge is assumed.
above=[(v/2**44,p) for v,p in values if v/2**44>662671875**2]
squares=[(isqrt(v.numerator),p) for v,p in above if v.denominator==1 and isqrt(v.numerator)**2==v.numerator]
ck(len(above)==894); ck(len(squares)==16)
ck(max(squares)==(703125000,(1,1,1,5,5,5,5)))
ck(vmax.denominator==1 and vmax.numerator%11==7)
ck(7 not in {x*x%11 for x in range(11)})
# Explicit Sylvester doubling checks through order 64.
H=[[1]]
for exponent in range(7):
    size=2**exponent
    ck(len(H)==size)
    for i,u in enumerate(H):
        for j,v in enumerate(H): ck(dot(u,v)==(size if i==j else 0))
    H=[r+r for r in H]+[r+[-x for x in r] for r in H]
print(f'Pure Ehlich templates above record: {len(above)}; square-compatible: {len(squares)}; largest square-compatible normalized root {max(squares)[0]} (template family only)')
# Restore the record dictionary (the two-row loop uses d_uv, not d).
print(f'Order 23 witness determinant: {d["determinant"]}; normalized 662671875')
print(f'Ehlich scalar template sweep: {len(P)} partitions; maximum {pmax}; normalized floor {upper} (analytic bridge not certified)')

# R05: check the three-row determinant formula and all scalar congruence candidates
# at orders 3 mod 4 through 63 (includes unrealizable triples, by design).
for n3 in range(3,64,4):
    vals=[v for v in range(-n3,n3+1) if v%4==3]
    for a,b,c in product(vals,repeat=3):
        t=n3**3-n3*(a*a+b*b+c*c)+2*a*b*c
        ck(t<=n3**3-3*n3-2)
        if a!=-1: ck(t<=n3**3-9*n3)
    ck(n3**3-3*n3-2==bareiss([[n3,-1,-1],[-1,n3,-1],[-1,-1,n3]]))
# Reindexing regression: arbitrary simultaneous permutations preserve the Gram identity.
H=[[1]]
for k in range(1,6):
    H=[r+r for r in H]+[r+[-x for x in r] for r in H]
    order=list(range(len(H))); rng.shuffle(order)
    M=[[H[i][j] for j in order] for i in order]
    for i,u in enumerate(M):
        for j,v in enumerate(M):ck(dot(u,v)==(len(H) if i==j else 0))
ck(2**22*662671875==2779447296000000)
# R06: normalize arbitrary sign matrices, not only pre-bordered inputs.
for size in range(1, 13):
    cases=(product((-1,1),repeat=size*size) if size<=3 else
           (tuple(rng.choice((-1,1)) for _ in range(size*size)) for _ in range(50)))
    for bits in cases:
        M=[bits[i*size:(i+1)*size] for i in range(size)]
        N=[[M[i][0]*M[0][0]*M[i][j]*M[0][j] for j in range(size)] for i in range(size)]
        C=[[(1-N[i][j])//2 for j in range(1,size)] for i in range(1,size)]
        ck(all(x==1 for x in N[0]) and all(r[0]==1 for r in N))
        ck(all(x in (0,1) for r in C for x in r))
        ck(abs(bareiss(M))==abs(bareiss(N)))
        ck(abs(bareiss(M))==2**(size-1)*abs(bareiss(C)))
        ck(bareiss(M)**2<=size**size)
# Exact rounded classical upper bound on the determinant lattice.
D=2**22*1089457290
ck(D**2<=23**23<(D+2**22)**2)
# Sample scalar AM-GM via integer products (no floating point).
for size in range(1,13):
    for _ in range(100):
        z=[rng.randrange(101) for _ in range(size)]
        ck(size**size*prod(z)<=sum(z)**size)
print(f'Order 23 classical lattice upper: {D}; normalized {D//2**22} (certified by R08 host build)')
# R07: test projection determinant/trace identities with exact integer arithmetic.
for size in range(1, 14, 2):
    cases=(product((-1,1),repeat=size*size) if size<=3 else
           (tuple(rng.choice((-1,1)) for _ in range(size*size)) for _ in range(60)))
    for bits in cases:
        M=[bits[i*size:(i+1)*size] for i in range(size)]
        c=[0]+[dot(row,M[0]) for row in M[1:]]
        B=[[size*x-ci*y for x,y in zip(row,M[0])] for ci,row in zip(c,M)]
        ck(bareiss(B)==size**size*bareiss(M))
        norms=[dot(row,row) for row in B]
        for i,v in enumerate(norms): ck(v==size**3-size*c[i]**2)
        ck(sum(norms)<=size*(size**3-(size-1)))
        ck(size**size*bareiss(B)**2<=sum(norms)**size)
        ck(size**(2*size)*bareiss(M)**2<=(size**3-size+1)**size)
projected_upper=1067016995
scale=23**23*2**22
ck((scale*projected_upper)**2<=12145**23<(scale*(projected_upper+1))**2)
print(f'Order 23 projected lattice upper: {2**22*projected_upper}; normalized {projected_upper} (certified by R08 host build)')
from template_moment_checks import verify
checks += verify(squares, ROOT/'data/order23_template_moments.json')
from r09_checks import verify as verify_r09
checks += verify_r09(ROOT, bareiss, dot, rng)
from r10_checks import verify as verify_r10
checks += verify_r10(ROOT, bareiss, dot, rng)
from r11_checks import verify as verify_r11
checks += verify_r11(ROOT, bareiss, dot, rng)
from r12_checks import verify as verify_r12
checks += verify_r12(ROOT, bareiss, dot, rng)
from r13_checks import verify as verify_r13
checks += verify_r13(ROOT, bareiss, dot, rng)
from r14_checks import verify as verify_r14
checks += verify_r14(ROOT, bareiss, dot, rng)
from r15_checks import verify as verify_r15
checks += verify_r15(ROOT, bareiss, dot, rng)
from r16_checks import verify as verify_r16
checks += verify_r16(ROOT, bareiss, dot, rng)
from r17_checks import verify as verify_r17
checks += verify_r17(ROOT, bareiss, dot, rng)
from r18_checks import verify as verify_r18
checks += verify_r18(ROOT, bareiss, dot, rng)
from r19_checks import verify as verify_r19
checks += verify_r19(ROOT, bareiss, dot, rng)
from r20_checks import verify as verify_r20
checks += verify_r20(ROOT, bareiss, dot, rng)
from r21_checks import verify as verify_r21
checks += verify_r21(ROOT, bareiss, dot, rng)
from r22_checks import verify as verify_r22
checks += verify_r22(ROOT, bareiss, dot, rng)
from r23_checks import verify as verify_r23
checks += verify_r23(ROOT, bareiss, dot, rng)
from r24_checks import verify as verify_r24
checks += verify_r24(ROOT, bareiss, dot, rng)
from r25_checks import verify as verify_r25
checks += verify_r25(ROOT, bareiss, dot, rng)
from r26_checks import verify as verify_r26
checks += verify_r26(ROOT, bareiss, dot, rng)
from r27_checks import verify as verify_r27
checks += verify_r27(ROOT, bareiss, dot, rng)
from r28_checks import verify as verify_r28
checks += verify_r28(ROOT, bareiss, dot, rng)
for n in range(3,40,4):
    for _ in range(8):
        A=[[rng.choice((-1,1)) for j in range(n)] for i in range(n)]
        G=[[dot(r,s) for s in A] for r in A]
        f=lambda x: ((x+1)//4)*(((x+1)//4)-1)
        assert sum(f(x) for r in G for x in r)==sum(f(G[i][j]) for i in range(n) for j in range(n) if i!=j)+n*f(n)
        checks+=1
assert 809-23*6*5==119
checks+=1
# R30: exact coupled budget and prime-field Paley witness.
for S in range(87,1040,8):
    for P in range(120):
        assert (2*S+16*P<=2086)==(2*S+1587+16*(P+690)<=14713)
        checks+=1
import re
literal=(ROOT/'Hadamard/Construction/Paley44.lean').read_text().split('!![',1)[1].split(']',1)[0]
M=[[int(x) for x in row.split(',')] for row in literal.split(';')]
assert len(M)==44 and all(len(r)==44 for r in M)
for i,r in enumerate(M):
    for j,t in enumerate(M):
        assert dot(r,t)==(44 if i==j else 0)
        checks+=1
assert abs(bareiss(M))==44**22
checks+=1
# R31: symmetric off-diagonal penalty lattice and coupled budget.
for t in range(-6,7):
    ck((2*t*(t-1))%4==0)
for S in range(87,1040,8):
    for P in range(0,120,4):
        if 2*S+16*P<=2086:
            ck(P<=116 and S+8*P<=1043)
print(f'PASS: {checks} cumulative independent exact checks (not a Lean build)')
