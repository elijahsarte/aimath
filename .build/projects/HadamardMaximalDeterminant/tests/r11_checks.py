"""R11: all matrix template bridge constants and exhaustive dichotomy checks."""
import json
from itertools import product
from math import lcm

def verify(root,bareiss,dot,rng):
    checks=0
    def ck(cond):
        nonlocal checks
        assert cond
        checks+=1
    records=json.loads((root/'data/order23_template_moments.json').read_text())
    for idx,r in enumerate(records,1):
        p=r['partition']; n=len(p); labels=[i for i,k in enumerate(p) for _ in range(k)]
        L=lcm(*(20+4*k for k in p)); a=[L//(20+4*k) for k in p]; W=L-sum(k*v for k,v in zip(p,a))
        G=[[23 if i==j else 3 if labels[i]==labels[j] else -1 for j in range(23)] for i in range(23)]
        K=[[L*W*(i==j)-4*W*a[labels[j]]*(labels[i]==labels[j])+20*a[labels[i]]*a[labels[j]] for j in range(23)] for i in range(23)]
        ck(bareiss(G)==(2**22*r['normalized_root'])**2)
        for i,j in product(range(23),repeat=2): ck(sum(G[i][k]*K[k][j] for k in range(23))==20*L*W*(i==j))
        for u,v in product(range(n),repeat=2):
            ck(sum(G[i][j] for i in range(23) for j in range(23) if labels[i]==u and labels[j]==v)==(p[u]*(20+3*p[u]) if u==v else -p[u]*p[v]))
        # Full quadratic form on every admissible profile, and deterministic nonadmissible samples.
        valid=0
        for q in product(*(range(k+1) for k in p)):
            s=[2*v-k for k,v in zip(p,q)]
            eq=3*L*W-4*W*sum(ai*si**2 for ai,si in zip(a,s))+20*sum(ai*si for ai,si in zip(a,s))**2
            if eq!=0: continue
            valid+=1
            x=[v for k,t in zip(p,q) for v in [1]*t+[-1]*(k-t)]
            ck(sum(x[i]*K[i][j]*x[j] for i in range(23) for j in range(23))==20*L*W)
            features=[1]+[s[i]*s[j] for i in range(n) for j in range(i,n)]
            ck(sum(u*v for u,v in zip(r['weights'],features))%3==0)
        ck(valid==r['allowed_profiles'])
        for _ in range(8):
            q=[rng.randrange(k+1) for k in p];s=[2*v-k for k,v in zip(p,q)]
            x=[v for k,t in zip(p,q) for v in [1]*t+[-1]*(k-t)]
            ck(sum(x[i]*K[i][j]*x[j] for i in range(23) for j in range(23))==23*L*W-4*W*sum(ai*si**2 for ai,si in zip(a,s))+20*sum(ai*si for ai,si in zip(a,s))**2)
    # Every ordered pair is moved to positions 0 and 1 by two transpositions.
    def swap(a,b,x): return b if x==a else a if x==b else x
    for i,j in product(range(23),repeat=2):
        if i==j: continue
        k=swap(0,i,j); e=[swap(0,i,swap(1,k,x)) for x in range(23)]
        ck(e[:2]==[i,j] and sorted(e)==list(range(23)))
    G=[[23 if i==j else -1 for j in range(23)] for i in range(23)]
    K=[[2 if i==j else 1 for j in range(23)] for i in range(23)]
    ck(bareiss(G)==24**22); ck(bareiss(K)==24)
    for i,j in product(range(23),repeat=2): ck(sum(G[i][k]*K[k][j] for k in range(23))==24*(i==j))
    ck(24**22<(2**22*1058960404+1)**2)
    # Exhaust all integer correlations allowed by the complementary branch and parity.
    for g in range(-23,24): ck(not(g*g<9 and g%4==3) or g==-1)
    for _ in range(30):
        A=[[rng.choice((-1,1)) for _ in range(23)] for _ in range(23)]
        B=[[(-1 if row.count(-1)%2 else 1)*v for v in row] for row in A]
        ck(bareiss(B)**2==bareiss(A)**2)
        for i,j in product(range(23),repeat=2):
            ck(dot(B[i],B[j])**2==dot(A[i],A[j])**2 and dot(B[i],B[j])%4==3)
        ck(abs(bareiss(A))<=2**22*1058960404)
    print('R11: all 16 concrete template inverse/moment bridges checked; exceptional/global dichotomy arithmetic checked (not Lean certification)')
    return checks
