"""Record-level Frobenius budget and prime-power Paley witness checks."""
from fractions import Fraction as Q
from math import isqrt
import re

def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    v=3898; t=Q(69); c=Q(1733,1000); mean=(529-t)/22; w=mean/t
    loss=Q(v)/(2*529*(1+c)**2)
    ck(c*c>=t/23); ck(loss==Q(1949000000,3951253881)); ck(mean==Q(230,11)); ck(w==Q(10,33)); ck(1-w==Q(23,33)); ck(529-(1-w)*t==23*mean)
    ck(mean**23/w==t*mean**22)
    small=23**23*(1-loss/23)**46; large=t*mean**22
    for a,b in [(small,661696954),(large,661380369)]:
        ck((2**22*b)**2<=a<(2**22*(b+1))**2)
        ck(isqrt(a.numerator//(a.denominator*2**44))==b)
        ck(a<(2**22*662671875)**2)
    ck(16065-12167==v); ck(max(n for n in range(16065) if n%8==1)==16057); ck(16057-12167==3890)
    for _ in range(64):
        A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
        G=[[dot(x,y) for y in A] for x in A]; F=sum(x*x for row in G for x in row)
        ck(F%8==1); ck(F-12167==sum(G[i][j]**2 for i in range(23) for j in range(23) if i!=j))
        ck(all(sum(G[i][j]**2 for i in range(23))%8==7 for j in range(23)))
        if F>=16065:ck(abs(bareiss(A))<=2**22*661696954)
    source=(root/'Hadamard/Construction/PaleyPrimePower.lean').read_text(encoding='utf-8')
    H=[list(map(int,row.split(','))) for row in re.search(r'def paley28 .*? := !!\[(.*?)\]',source)[1].split(';')]
    ck(len(H)==28 and all(len(row)==28 for row in H))
    for i,row in enumerate(H):
        for x in row:ck(x in (-1,1))
        for j,other in enumerate(H):ck(dot(row,other)==28*(i==j))
    ck(abs(bareiss(H))==28**14)
    print('R23: Frobenius threshold 16065 implies normalized upper 661696954, above-record cap 16057 and off-diagonal budget 3890; Paley order 28 checked (Lean pending)')
    return count
