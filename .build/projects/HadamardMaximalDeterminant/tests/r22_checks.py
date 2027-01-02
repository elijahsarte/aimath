"""Parity-variance dichotomy and new edited-template certificates, exact arithmetic."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations_with_replacement, product
import json,re
IDS=(21,28,37,16,30)
def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    m=39; S=215; t=Q(447,10); c=Q(279,200); V=906
    loss=Q(V)/(2*529*(c+1)**2); mean=(529-t)/22; w=mean/t
    ck(c*c>=t/23); ck(loss==Q(18120000,121374289)); ck(mean==Q(4843,220)); ck(w==Q(4843,9834)); ck(1-w==Q(4991,9834)); ck(529-(1-w)*t==23*mean); ck(mean**23/w==t*mean**22)
    ck(223==min(s for s in range(216,240) if s%8==7)); ck(2*223+460==V)
    low=Q((m*m*529+(2*m+23)*S)**23,23**23*(m**22*(m+23))**2)
    small=23**23*(1-loss/23)**46; large=t*mean**22
    for a,b in [(low,930863827),(small,937913818),(large,937785530)]:
        ck((2**22*b)**2<=a<(2**22*(b+1))**2)
        ck(isqrt(a.numerator//(a.denominator*2**44))==b)
    ck(max(low,small,large)<(2**22*995418444)**2)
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
    print(f'R22: parity-variance target 937913818 normalized, five additional edited-template proof candidates, {total} full-domain profile comparisons (Lean pending)')
    return count
