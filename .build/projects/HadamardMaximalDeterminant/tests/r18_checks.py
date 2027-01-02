"""R18 exact regressions: attenuation cutoff and generated certificate data."""
import json
from math import isqrt
from itertools import combinations_with_replacement, product
IDS = (3,8,10,11,12,13,17,23)
def verify(root, bareiss, dot, rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    k=50; s=1585; den=23**23*(k**22*(k-23))**2*2**44
    num=(k*k*529+(23-2*k)*s)**23
    q=isqrt(num//den)
    ck(q==662588352); ck(q*q*den<=num<(q+1)**2*den); ck(q<662671875)
    T=[[k*(i==j)-1 for j in range(23)] for i in range(23)]
    ck(bareiss(T)==k**22*(k-23))
    for _ in range(32):
        A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
        col=[sum(A[i][j] for i in range(23)) for j in range(23)]
        B=[[k*A[i][j]-col[j] for j in range(23)] for i in range(23)]
        ck(sum(x*x for row in B for x in row)==k*k*529+(23-2*k)*sum(x*x for x in col))
        ck(sum(x*x for x in col)%8==7)
    ck(1200455==k*k*529+(23-2*k)*s)
    ck(max(x for x in range(1585) if x%8==7)==1583)
    certs=json.loads((root/'data/r16_perturbation_profiles.json').read_text()); total=0
    for idx in IDS:
        c=certs[idx-1]; M=c['coeff']; r=len(M); pairs=list(combinations_with_replacement(range(r),2)); w=c['weights']; target=c['target'];good=0
        for x in product(*(range(-s,s+1,2) for s in c['sizes'])):
            q1=sum(M[i][j]*x[i]*x[j] for i,j in pairs if i==j)+2*sum(M[i][j]*x[i]*x[j] for i,j in pairs if i!=j)
            q2=sum(x[i]*M[i][j]*x[j] for i in range(r) for j in range(r))
            ck(q1==q2);total+=1
            if q1==3*c['den']:
                good+=1;ck(sum(w[k]*x[i]*x[j] for k,(i,j) in enumerate(pairs))%3==0)
        ck(good==2*c['allowed']);ck(sum(a*b for a,b in zip(w,target))%3!=0)
    print(f'R18: 8 additional edited-template proof candidates, {total} full-domain polynomial comparisons; high total-Gram cutoff 1585 gives normalized 662588352 (Lean pending)')
    return count
