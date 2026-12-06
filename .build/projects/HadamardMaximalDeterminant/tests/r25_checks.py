"""Eighth-root polynomial certificates and exact lattice bounds."""
from fractions import Fraction as Q
from math import isqrt
import json

def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    data=json.loads((root/'data/r25_spectral.json').read_text())
    for tag in ('global','record'):
        d=data[tag]; c,t,K,loss=map(Q,(d['c'],d['t'],d['K'],d['loss'])); V=d['V']; P=list(map(Q,d['P']))
        ck(c**8>=t/23);ck(K==sum(c**i for i in range(8))**2/sum((7-i)*c**i for i in range(7)))
        ck(Q(d['exact_loss'])==Q(V)/(8*529*K));ck(0<loss<=Q(d['exact_loss']));ck(len(P)==14)
        for p in P:ck(p>0)
        for i in range(15):
            a=(K*(7-i) if i<7 else 0)-min(i+1,15-i)
            ck(a==(c*P[i] if i<14 else 0)-(P[i-1] if i else 0))
        for i in range(int(c*1000)+1):
            y=Q(i,1000);ck((y**8-1)**2<=K*(y**8-8*y+7))
        mean=(529-t)/22;w=mean/t
        ck(0<w<1);ck(529-(1-w)*t==23*mean);ck(mean**23/w==t*mean**22)
        for a,b in zip((23**23*(1-loss/23)**184,t*mean**22),d['ceilings']):
            ck((2**22*b)**2<=a<(2**22*(b+1))**2)
            ck(isqrt(a.numerator//(a.denominator*2**44))==b)
    m=32;S=183;low=Q((m*m*529+(2*m+23)*S)**23,23**23*(m**22*(m+23))**2)
    L=data['low'];ck((2**22*L)**2<=low<(2**22*(L+1))**2);ck(max(data['global']['ceilings'])<=L<899868107)
    ck(2*191+460==data['global']['V']);ck(14721-12167==data['record']['V']);ck(max(data['record']['ceilings'])<662671875)
    ck(14713%8==1 and 14721-14713==8);ck(14713-12167==2546)
    ck(max(s for s in range(0,(14713-12627)//2+1) if s%8==7)==1039)
    T=[[m*(i==j)+1 for j in range(23)] for i in range(23)];ck(bareiss(T)==m**22*(m+23))
    for _ in range(32):
        A=[[rng.choice((-1,1)) for j in range(23)] for i in range(23)]
        A=[r if r.count(-1)%2==0 else [-x for x in r] for r in A]
        G=[[dot(x,y) for y in A] for x in A];s=sum(map(sum,G));f=sum(x*x for r in G for x in r)
        ck(s%8==7);ck(f%8==1);ck(f>=2*s+12627)
        col=[sum(A[i][j] for i in range(23)) for j in range(23)]
        ck(sum((m*A[i][j]+col[j])**2 for i in range(23) for j in range(23))==m*m*529+(2*m+23)*s)
    print(f'R25: eighth-root global target {L}; Frobenius threshold 14721, above-record cap 14713 and parity total cap 1039 (Lean pending)')
    return count
