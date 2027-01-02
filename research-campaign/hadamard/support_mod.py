"""OpenAI Codex. An inverse-label obstruction at support size twice an odd modulus."""
from shape_four import solve
from math import gcd,isqrt

EXAMPLE=((2,5),(2,6),(3,4),(5,7),(5,8),(5,9),(6,7),(6,8),(6,10),
         (9,11),(9,12),(10,11),(10,12),(7,13),(8,14),(13,15),(13,16),
         (14,15),(14,16),(11,15),(12,16),
         *((i,j)for i in (17,21,22)for j in (18,19,20)))
ROWS=(-1,7,7,3,3,-1,-1)+(3,)*16


def certificate(R,r,x,D,p):
    assert p>1 and p%2 and D%p==0
    s=[(v+p//2)%p-p//2 for v in x]
    assert set(s)<={0,1,-1} and sum(abs(v)for v in s)==2*p
    y=[sum(a*b for a,b in zip(row,s))for row in R]
    assert all(v%(2*p)==0 for v in y)
    y=[v//(2*p) for v in y]
    k=sum(a*b for a,b in zip(s,y))
    t=sum(a*b for a,b in zip(s,r))
    assert k%(2*p)==t%(2*p)==0
    k//=2*p
    t//=2*p
    norm=sum(v*v for v in y)
    assert k>=abs(t) and (k-t)%2==0
    return k,t,norm,24*k-2*k*k+t*t,20*k+2*k*k+t*t


def example():
    R=[[24*(a==b)-1 for b in range(23)]for a in range(23)]
    assert len(EXAMPLE)==30
    for a,b in EXAMPLE:
        assert a!=b and R[a][b]==-1
        R[a][b]=R[b][a]=3
    assert sorted(row.count(3)for row in R)==[0,0,1,1,2]+[3]*16+[4,4]
    assert sum(v*v for v in ROWS)==23+8*30
    x,D=solve(R,ROWS)
    assert sum(a*b for a,b in zip(x,ROWS))==23*D
    g=gcd(*x,D)
    X=[a//g for a in x]
    assert D//g==189 and X==[42,105,108,63,63,-9,-9,69,69,60,60,45,45,45,45,51,51]+[49]*6
    assert all(sum(a*b for a,b in zip(row,X))==189*v for row,v in zip(R,ROWS))
    c=certificate(R,ROWS,X,189,3)
    assert c==(5,3,167,79,159)
    assert D==6982952955561154475175444480000 and isqrt(D)**2!=D
    print(D,c)

if __name__=='__main__':example()
