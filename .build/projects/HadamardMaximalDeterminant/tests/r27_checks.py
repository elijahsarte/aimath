"""R27 coupled weighted projection, graded penalties, and exact profile checks."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations_with_replacement, product
import json,re
IDS=(22,43)
def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    for u,v,t,cap,b,energy in [(2,3,1110474,69724,289,919),(3,4,2473108,130629,225,983)]:
        factor=23**23*v*u**22
        K=(22*u*u+v*v)*12167
        c,d=23*u*u,23*(v*v-u*u)
        target=23**23*factor**2*(2**22*662671876)**2
        ck(t**23<target<=(t+1)**23);ck(K-t-1==cap)
        limit=(cap-d*b)//c+529
        ck(limit-(limit-7)%8==energy)
        for _ in range(16):
            A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
            A=[row if row.count(-1)%2==0 else [-x for x in row] for row in A]
            G=[[dot(x,y) for y in A] for x in A]
            cs=[0]+[G[i][0] for i in range(1,23)]
            B=[[(v if i==1 else u)*(23*A[i][j]-cs[i]*A[0][j]) for j in range(23)] for i in range(23)]
            ck(bareiss(B)==factor*bareiss(A))
            ck(sum(dot(row,row) for row in B)==K-c*sum(x*x for x in cs)-d*cs[1]**2)
            ck(sum(x*x for x in cs)==sum(G[i][0]**2 for i in range(23))-529)
            E=sum(i!=j and G[i][j] not in (-1,3) for i in range(23) for j in range(23))
            H=sum(i!=j and G[i][j] not in (-5,-1,3,7) for i in range(23) for j in range(23))
            S=sum(map(sum,G));F=sum(x*x for row in G for x in row)
            ck(F>=2*S+12627+32*E+64*H);ck(H<=E);ck(H%2==0)
    for x in range(-21,24,4):
        ck(x*x>=2*x+3+32*(x not in (-1,3))+64*(x not in (-5,-1,3,7)))
    ck((2086-2*87)//96==19)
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
    print(f'R27: coupled column caps 919 at square >=289 and 983 at square >=225; severe count cap 19; two edited-template candidates, {total} full-domain profile comparisons (Lean pending)')
    return count
