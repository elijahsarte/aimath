"""Check endpoint weights and the six-cycle dichotomy on 4x4 masks."""
from fractions import Fraction as F
from two_cliques import rows,cols,bit,frames

checked=0
for m in range(65536):
    if min((m & line).bit_count() for line in rows+cols)<2:
        continue
    if any(m & c == c for c,e in frames):
        continue
    A=[[j for j in range(4) if m & bit(i,j)] for i in range(4)]
    B=[[i for i in range(4) if m & bit(i,j)] for j in range(4)]
    d=min(map(len,A+B))
    for X,Y in [(A,B),(B,A)]:
        for x,N in enumerate(X):
            ends=[{} for _ in Y]
            for a in N:
                for b in Y[a]:
                    if b!=x:
                        for y in X[b]:
                            if y!=a:
                                ends[y][a,b]=F(1,(len(Y[a])-1)*(len(X[b])-1))
            assert sum(sum(z.values()) for z in ends)==len(N)
            for z in ends:
                assert len({a for a,b in z})<=1 or len({b for a,b in z})<=1
                assert sum(z.values())<=F(1,d-1)
                checked+=1
print(checked)
assert checked==12096
