"""Exact R10 checks for the block bridge and conditional residual budget."""
from itertools import product
from math import isqrt

def verify(root,bareiss,dot,rng):
    checks=0
    def ck(cond):
        nonlocal checks
        assert cond
        checks+=1
    labels=[0]*5+[1]*5+[2]*5+[3]*8
    a=[13,13,13,10]; L=520; W=245
    G=[[23 if i==j else 3 if labels[i]==labels[j] else -1 for j in range(23)] for i in range(23)]
    K=[[L*W*(i==j)-4*W*a[labels[j]]*(labels[i]==labels[j])+20*a[labels[i]]*a[labels[j]] for j in range(23)] for i in range(23)]
    for i,j in product(range(23),repeat=2):
        ck(sum(G[i][k]*K[k][j] for k in range(23))==20*L*W*(i==j))
    ck(sum(G[i][j] for i in range(5) for j in range(5))==175)
    ck(sum(G[i][j] for i in range(5) for j in range(5,10))==-25)
    # Exhaust the sign-block counts, evaluating the full quadratic form on representative columns.
    for q in product(range(6),range(6),range(6),range(9)):
        x=[v for k,p in zip([5,5,5,8],q) for v in [1]*p+[-1]*(k-p)]
        s=[sum(x[i] for i in range(23) if labels[i]==j) for j in range(4)]
        ck(s==[2*p-k for p,k in zip(q,[5,5,5,8])])
        z=sum(ai*si for ai,si in zip(a,s))
        lhs=sum(x[i]*K[i][j]*x[j] for i in range(23) for j in range(23))
        rhs=23*L*W-4*W*sum(ai*si**2 for ai,si in zip(a,s))+20*z*z
        ck(lhs==rhs)
        ck(lhs!=20*L*W or (2*s[0]**2+s[0]*s[1])%3==0)
    # Random sign matrices with exceptional correlations; test exact residual trace and lattice bound.
    for _ in range(120):
        A=[[rng.choice((-1,1)) for _ in range(23)] for _ in range(23)]
        c=[0]+[dot(A[i],A[0]) for i in range(1,23)]
        if c[1]**2<9: continue
        B=[[23*v-ci*w for v,w in zip(row,A[0])] for row,ci in zip(A,c)]
        tr=sum(dot(row,row) for row in B[1:])
        ck(tr<=266984)
        ck(22**22*23**46*bareiss(A)**2<=23**3*266984**22)
    bound=1058960404
    scale=22**22*23**46*2**44
    ck(scale*bound**2<=23**3*266984**22<scale*(bound+1)**2)
    ck(isqrt((23**3*266984**22)//scale)==bound)
    print(f'R10 conditional exceptional-correlation lattice target: {bound*2**22}; normalized {bound} (not unrestricted)')
    print('R10 exact (5,5,5,8) template quadratic bridge checks passed; new Lean proofs pending')
    return checks
