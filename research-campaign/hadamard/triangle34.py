"""OpenAI Codex. An exact five-node log-determinant comparison."""
from fractions import Fraction as Q
from itertools import product
from degree_four import profiles
from math import ceil
from functools import lru_cache

record=2779447296000000


def log_bounds(x):
    y=(x-1)/(x+1)
    assert abs(y)<1
    m=24
    start=sum(2*y**(2*j+1)/(2*j+1)for j in range(m))
    err=2*abs(y)**(2*m+1)/((2*m+1)*(1-y*y))
    return start-err,start+err


a,b,M=Q(-31,100),Q(21,100),Q(23,40)
goal=log_bounds(Q(8*record**2,24**23))[0]-3*log_bounds(Q(2))[1]


def polynomial(A,L,end,M):
    h=b-a
    B=1/(1+a)
    C=(3*(L-A)/h-2*B-1/(1+b))/h
    D=(B+1/(1+b)-2*(L-A)/h)/h**2
    E=(end-A-(M-a)*(B+(M-a)*(C+(M-a)*D)))/((M-a)*(M-b))**2
    c=(A-a*(B-a*(C-a*D))+E*a*a*b*b,
       B-2*a*C+3*a*a*D-2*a*b*(a+b)*E,
       C-3*a*D+E*(a*a+4*a*b+b*b),
       D-2*(a+b)*E,E)
    for x,y in ((a,A),(b,L),(M,end)):
        assert sum(s*x**j for j,s in enumerate(c))==y
        if x!=M:assert sum(j*s*x**(j-1) for j,s in enumerate(c))==1/(1+x)
    assert c[3]>0 and c[4]<0
    return c


@lru_cache(None)
def corners(top):
    out=[polynomial(*args,top)for args in product(*(log_bounds(1+x)for x in(a,b,top)))]
    for c in out:
        def penalty(d):
            return (1152*c[3]-1984*c[4])*d*d+256*c[4]*d**3
        for d in range(1,4):
            assert penalty(d+1)+penalty(d-1)>2*penalty(d)
    return out


@lru_cache(None)
def threshold(m,S,P,F=0,top=M):
    t=(23,Q(-23,24),Q(529+16*m,24**2),
       Q(-48*S+24*23*m-23**3,24**3),
       Q(256*(2*S-2*m+8*F)-256*P+64*23*S+32*(2*m)**2-32*23**2*m+23**4,24**4))
    return min((goal-sum(x*y for x,y in zip(c,t)))*36/c[3] for c in corners(top))


def summary():
    out={}
    for degrees in profiles(2):
        d=[i for i,n in enumerate(degrees) for _ in range(n)]
        m=sum(d)//2
        if m<29:continue
        S=sum(i*i for i in d)
        P=sum(i**3 for i in d)-6
        bound=threshold(m,S,P)
        out[m,S]=min(out.get((m,S),100),ceil(bound))
    assert [min(v for (k,S),v in out.items() if k==m) for m in range(29,36)]==[1,2,3,4,5,7,8]
    print(sorted(out.items()))
    print('minimum',[(m,min(v for (k,S),v in out.items() if k==m)) for m in range(29,36)])


def triangle_floor(m,S,P,top):
    for t in range(47):
        k=3*t//m
        F=(k*3*t-k*(k+1)//2*m+1)//2
        if t>=threshold(m,S,P,F,top):return t
    return 47


def general():
    result=[]
    for m in range(29,47):
        vals=[]
        for k in range(24):
            if 2*m<4*k or 2*m>4*k+3*(23-k):continue
            q,h=divmod(2*m-4*k,max(23-k,1))
            S=16*k+(23-k)*q*q+h*(2*q+1)
            P=64*k+(23-k)*q**3+h*(3*q*q+3*q+1)-k*max(0,5-k)
            vals.append(triangle_floor(m,S,P,Q(2,3) if k else Q(1,2)))
        result.append(min(vals))
    print('general',result)
    assert result==[0,1,3,4,5,6,7,9,11,12,14,16,19,21,23,25,27,29]


if __name__=='__main__':
    summary()
    general()
