"""R21 exact rational refinement and mixed Paley seed checks."""
from fractions import Fraction as Q
from math import isqrt

def verify(root, bareiss, dot, rng):
    count=0
    def ck(v):
        nonlocal count
        assert v
        count+=1
    t=Q(391,10); c=Q(163,125); C=529*(c+1)**2
    loss=Q(506)/(2*C); mean=(529-t)/22; w=mean/t
    ck(c*c>t/23)
    ck(loss==Q(171875,1907712))
    ck(w==Q(213,374)); ck(1-w==Q(161,374))
    ck(mean==Q(4899,220)); ck(529-(1-w)*t==23*mean)
    low=23**23*(1-loss/23)**46; high=t*mean**22
    ck(mean**23/w==high)
    for v,expected in [(low,995418444),(high,995315618)]:
        ck((2**22*expected)**2<=v<(2**22*(expected+1))**2)
        ck(isqrt(v.numerator//(v.denominator*2**44))==expected)
    ck(max(low,high)<Q(23**23)*(1-Q(99,23*1127))**46)
    for den in range(1,65):
        for num in range(int(c*den)+1):
            y=Q(num,den); x=23*y*y
            ck((x-23)**2<=C*(y-1)**2)
    def paley(q):
        residues={i*i%q for i in range(1,q)}
        return [[1]*(q+1)]+[[-1]+[1 if i==j or (j-i)%q in residues else -1 for j in range(q)] for i in range(q)]
    a,b=paley(11),paley(19)
    h=[[a[i][j]*b[u][v] for j in range(12) for v in range(20)] for i in range(12) for u in range(20)]
    for i,row in enumerate(h):
        ck(all(x in (-1,1) for x in row))
        for j in range(i+1): ck(dot(row,h[j])==(240 if i==j else 0))
    print('R21: refined spectral ceilings 995418444 and 995315618 normalized; mixed Paley order 240 Gram checked (new Lean proofs pending)')
    return count
