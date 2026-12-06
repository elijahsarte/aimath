"""R26 weighted projection, exceptional-count budget, and exact profile checks."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations_with_replacement, product
import json,re
IDS=(40,41)
def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    u,v=13,23
    T=u*u*22*12167+v*v*(12167-23*361)
    factor=23**24*13**22
    ck(T==47280962)
    bound=Q(T**23,23**23*factor**2)
    ck(isqrt(bound.numerator//(bound.denominator*2**44))==613960831)
    ck((2**22*613960831)**2<=bound<(2**22*613960832)**2)
    ck(613960831<662671875)
    ck(14713-12627==2086);ck((2086-2*87)//32==59)
    for g in range(-21,24,4):
        ck(g*g>=2*g+3+32*(g not in (-1,3)))
    for _ in range(32):
        A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
        A=[row if row.count(-1)%2==0 else [-x for x in row] for row in A]
        G=[[dot(x,y) for y in A] for x in A]
        E=sum(i!=j and G[i][j] not in (-1,3) for i in range(23) for j in range(23))
        S=sum(map(sum,G)); F=sum(x*x for row in G for x in row)
        ck(F>=2*S+12627+32*E);ck(E%2==0)
        c=[0]+[dot(A[i],A[0]) for i in range(1,23)]
        scales=[v if i==1 else u for i in range(23)]
        B=[[scales[i]*(23*A[i][j]-c[i]*A[0][j]) for j in range(23)] for i in range(23)]
        ck(bareiss(B)==factor*bareiss(A))
        for i in range(23):ck(dot(B[i],B[i])==scales[i]**2*(12167-23*c[i]**2))
        ck(sum(dot(row,row) for row in B)<=u*u*22*12167+v*v*(12167-23*c[1]**2))
    for a in (-23,-21,-19,19,21,23):
        A=[[1]*23]+[[1]*((23+a)//2)+[-1]*((23-a)//2)]+[[rng.choice((-1,1)) for j in range(23)] for i in range(21)]
        c=[0]+[dot(A[i],A[0]) for i in range(1,23)]
        B=[[(v if i==1 else u)*(23*A[i][j]-c[i]*A[0][j]) for j in range(23)] for i in range(23)]
        ck(c[1]==a);ck(sum(dot(row,row) for row in B)<=T);ck(bareiss(B)==factor*bareiss(A));ck(abs(bareiss(A))<=2**22*613960831)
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
    print(f'R26: weighted pair ceiling 613960831 at squared correlation >=361; exceptional count cap 59; two edited-template candidates, {total} full-domain profile comparisons (Lean pending)')
    return count
