"""Exact R09 tests; no kernel or proof certification claim."""
from fractions import Fraction
from itertools import product
from math import lcm, prod
import json
from pathlib import Path


def verify(root, bareiss, dot, rng):
    checks=0
    def ck(condition):
        nonlocal checks
        assert condition
        checks+=1
    # The exact residual Gram split is verified even on singular matrices.
    for m in range(3,14,2):
        cases = (product((-1,1),repeat=m*m) if m==3 else
                 (tuple(rng.choice((-1,1)) for _ in range(m*m)) for _ in range(50)))
        for bits in cases:
            A=[bits[i*m:(i+1)*m] for i in range(m)]
            c=[0]+[dot(row,A[0]) for row in A[1:]]
            B=[[m*x-ci*y for x,y in zip(row,A[0])] for ci,row in zip(c,A)]
            G=[[dot(u,v) for v in B] for u in B]
            tail=[r[1:] for r in G[1:]]
            ck(G[0][0]==m**3)
            ck(all(G[0][i]==G[i][0]==0 for i in range(1,m)))
            ck(all(tail[i][i]<=m**3-m for i in range(m-1)))
            ck(bareiss(G)==m**3*bareiss(tail))
            ck(bareiss(tail)<=(m**3-m)**(m-1))
            ck((m**m*bareiss(A))**2<=m**3*(m**3-m)**(m-1))
    # Exact integer rounding; improve R08 by 914 normalized lattice units.
    bound=1067016081; scale=23**23*2**22; value=23**3*12144**22
    ck((scale*bound)**2<=value<(scale*(bound+1))**2)
    ck(bound<1067016995)
    # Every block sign sum has the required finite-domain encoding.
    for k in range(12):
        for row in product((-1,1),repeat=k):
            x=sum(v==1 for v in row)
            ck(0<=x<=k and sum(row)==2*x-k)
    records=json.loads((root/'data/order23_template_moments.json').read_text())
    # Verify the scaled inverse by matrix multiplication, not just a scalar
    # Sherman-Morrison formula; test the profile equation on every admissible
    # profile and its modular consequence on the entire finite domain.
    profiles_checked=0
    for rec in records:
        p=rec['partition']; w=rec['weights']; labels=[i for i,k in enumerate(p) for _ in range(k)]
        L=lcm(*(20+4*k for k in p)); a=[L//(20+4*k) for k in p]; W=L-sum(k*b for k,b in zip(p,a)); t=20*L*W
        G=[[23 if i==j else 3 if labels[i]==labels[j] else -1 for j in range(23)] for i in range(23)]
        K=[[L*W*(i==j)-4*W*a[labels[i]]*(labels[i]==labels[j])+20*a[labels[i]]*a[labels[j]] for j in range(23)] for i in range(23)]
        for i in range(23):
            for j in range(23):
                ck(sum(G[i][k]*K[k][j] for k in range(23))==t*(i==j))
        pairs=[(i,j) for i in range(len(p)) for j in range(i,len(p))]
        sparse=[(v,i,j) for v,(i,j) in zip(w[1:],pairs) if v]
        admissible=0
        for s in product(*(range(-k,k+1,2) for k in p)):
            profiles_checked+=1
            eq=3*L*W-4*W*sum(b*x*x for b,x in zip(a,s))+20*sum(b*x for b,x in zip(a,s))**2
            sep=(w[0]+sum(v*s[i]*s[j] for v,i,j in sparse))%3
            ck(eq!=0 or sep==0)
            if eq==0:
                admissible+=1
                x=[v for k,z in zip(p,s) for v in ([1]*((k+z)//2)+[-1]*((k-z)//2))]
                ck(sum(x[i]*K[i][j]*x[j] for i in range(23) for j in range(23))==t)
        ck(admissible==rec['allowed_profiles'])
    print(f'R09 exact block-projected lattice target: {bound*2**22}; normalized {bound} (certified by R09 host build)')
    print(f'R09: {profiles_checked} full-domain modular implications and {len(records)*23**2} scaled inverse entries checked; not Lean certification')
    return checks
