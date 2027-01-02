"""Fourth-root variance dichotomy and new edited-template certificates, exact arithmetic."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations_with_replacement, product
import json,re
IDS=(24,31,32)
def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    m=33; S=191; t=Q(241,5); c=Q(301,250); V=858
    K=(c+1)**2*(c*c+1)**2/(c*c+2*c+3)
    loss=Q(V)/(4*529*K); mean=(529-t)/22; w=mean/t
    ck(c**4>=t/23); ck(K==Q(7116381998539801,1674222656250000))
    ck(loss==Q(27624673828125000,289582005940581133)); ck(mean==Q(1202,55)); ck(w==Q(1202,2651)); ck(1-w==Q(1449,2651))
    ck(529-(1-w)*t==23*mean); ck(mean**23/w==t*mean**22)
    ck(199==min(s for s in range(192,216) if s%8==7)); ck(2*199+460==V)
    # Compare every coefficient, not just sampled points, in the polynomial certificate.
    # Ascending coefficients of P(y) where K(y²+2y+3)-(y+1)²(y²+1)²=(c-y)P(y).
    P=[Q(21788397939501,2232296875000),Q(11306319409969,837111328125),Q(191508901,15625000),Q(428601,62500),Q(801,250),Q(1)]
    expected=[3*K-1,2*K-2,K-3,-4,-3,-2,-1]
    for a in P:ck(a>0)
    for i in range(7):ck((c*P[i] if i<6 else 0)-(P[i-1] if i>0 else 0)==expected[i])
    for i in range(1205):
        y=Q(i,1000);ck((y**4-1)**2<=K*(y**4-4*y+3))
    low=Q((m*m*529+(2*m+23)*S)**23,23**23*(m**22*(m+23))**2)
    small=23**23*(1-loss/23)**92; large=t*mean**22
    for a,b in [(low,896970136),(small,899868107),(large,899131420)]:
        ck((2**22*b)**2<=a<(2**22*(b+1))**2)
        ck(isqrt(a.numerator//(a.denominator*2**44))==b)
    ck(max(low,small,large)<(2**22*937913818)**2)
    T=[[m*(i==j)+1 for j in range(23)] for i in range(23)];ck(bareiss(T)==m**22*(m+23))
    for _ in range(32):
        A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
        A=[row if row.count(-1)%2==0 else [-x for x in row] for row in A]
        G=[[dot(x,y) for y in A] for x in A]; s=sum(map(sum,G)); frob=sum(x*x for row in G for x in row)
        ck(all(x%4==3 for row in G for x in row)); ck(s%8==7);ck(frob>=2*s+12627)
        col=[sum(A[i][j] for i in range(23)) for j in range(23)]
        ck(sum(x*x for x in col)==s); ck(sum((m*A[i][j]+col[j])**2 for i in range(23) for j in range(23))==m*m*529+(2*m+23)*s)
    certs=json.loads((root/'data/r16_perturbation_profiles.json').read_text());total=0
    for idx in IDS:
        d=certs[idx-1]; M=d['coeff'];r=len(M);pairs=list(combinations_with_replacement(range(r),2));w=d['weights'];target=d['target'];good=0
        source=(root/f'Hadamard/Certificates/EditedTemplate{idx:02d}.lean').read_text()
        label=list(map(int,re.search(r'def editedLabel\d+ .*? := !\[(.*?)\]',source)[1].split(',')))
        block=[list(map(int,row.split(','))) for row in re.search(r'def editedBlock\d+ .*? := !!\[(.*?)\]',source)[1].split(';')]
        G=[[23 if i==j else block[label[i]][label[j]] for j in range(23)] for i in range(23)]
        K=[[(d['den'] if i==j else 0)-M[label[i]][label[j]] for j in range(23)] for i in range(23)]
        for i in range(23):
            for j in range(23):ck(sum(G[i][k]*K[k][j] for k in range(23))==(20*d['den'] if i==j else 0))
        ck(bareiss(G)==(2**22*d['candidate']['normalized_root'])**2)
        for a,b in pairs:ck(sum(G[i][j] for i in range(23) if label[i]==a for j in range(23) if label[j]==b)==target[pairs.index((a,b))])
        for x in product(*(range(-s,s+1,2) for s in d['sizes'])):
            q1=sum(M[i][j]*x[i]*x[j]*(1 if i==j else 2) for i,j in pairs)
            q2=sum(x[i]*M[i][j]*x[j] for i in range(r) for j in range(r))
            ck(q1==q2);total+=1
            if q1==3*d['den']:
                good+=1;ck(sum(w[k]*x[i]*x[j] for k,(i,j) in enumerate(pairs))%3==0)
        ck(good==2*d['allowed']);ck(sum(a*b for a,b in zip(w,target))%3!=0)
    print(f'R24: fourth-root variance target 899868107 normalized, three additional edited-template proof candidates, {total} full-domain profile comparisons (Lean pending)')
    return count
