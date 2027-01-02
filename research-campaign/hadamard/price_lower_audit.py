"""OpenAI Codex. Compare dual prices to exact centered least squares."""
from itertools import combinations
from fractions import Fraction as Q
from random import Random

def minimum(edges,d,v):
    n=len(d)
    m=len(edges)
    M=[[Q(12*(i==j and i<n)) for j in range(n+1)] for i in range(n+1)]
    for (i,j),z in zip(edges,v):
        row=[int(h in (i,j))-Q(d[h],m) for h in range(n)]+[z]
        for a,x in enumerate(row):
            for b,y in enumerate(row):
                M[a][b]+=4*x*y
    for i in range(n):
        assert M[i][i]>0
        for j in range(i+1,n+1):
            t=M[j][i]/M[i][i]
            for k in range(i+1,n+1):
                M[j][k]-=t*M[i][k]
    return M[n][n]

def audit():
    rng=Random(14)
    checked=gain=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            d=[sum(i in e for e in edges) for i in range(n)]
            if max(d)>3:continue
            q=[rng.randrange(-500,501) for _ in d]
            dot=sum(x*y for x,y in zip(d,q))
            v=[len(edges)*(q[i]+q[j])-dot for i,j in edges]
            assert sum(v)==0
            val=minimum(edges,d,v)
            loss=sum(x*x for x in v)
            star=sum(sum(x for e,x in zip(edges,v) if i in e)**2 for i in range(n))
            dual=[]
            for a,b in [(1,3),(2,5),(1,2),(3,5)]:
                price=Q(3069*(8*a*b-4*a*a)*loss-4096*a*a*star,3069*b*b)
                assert 0<=price<=val
                dual.append(price)
            assert dual[0]>=Q(85,64)*loss
            gain+=max(dual)>Q(4,3)*loss
            checked+=1
    print('PASS',checked,gain)

if __name__=='__main__':
    assert __debug__
    audit()
