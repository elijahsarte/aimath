"""OpenAI Codex. Exact rational tests for the boundary centroid with product factors."""
from fractions import Fraction as F
from math import comb, prod
from derivative_prefix import goodman


def mul(x,y):
    out=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i+j]+=a*b
    return out


def polynomial(bs):
    x=[F(1)]
    for b in bs:
        x=mul(x,[1,b])
    return x


def divide(bs,e):
    # Coefficients through the requested order in prod(1-b*y)^(-1) times e.
    v=e[:]
    for b in bs:
        for j in range(1,len(v)):
            v[j]+=b*v[j-1]
    return v


def check(bs):
    Q=polynomial(bs)
    a=sum(b/(1+b) for b in bs)
    assert a==sum(i*x for i,x in enumerate(Q))/sum(Q)
    assert sum(Q)<=2
    assert 2*a*(prod((1+b)/(1-b) for b in bs)-2)<=1
    count=0
    for p in range(1,13):
        d=2*p+1
        for k in range(1,p+1):
            s=p-k
            W=(-1)**s*comb(2*p,s)
            q=F(p+k,2*p)
            e=[comb(d,j) for j in range(s+1)]
            P=[0]*(k-1)+[(-1)**j*x for j,x in enumerate(divide(bs,e))]
            A=mul(Q,P)
            J=sum(A)/W
            assert J==sum(Q)*divide(bs,[comb(2*p,j) for j in range(s+1)])[-1]/abs(W)
            assert 2*a*(J-2)<=F(s,p)
            tail=[F(0)]*len(bs)
            for i,b in enumerate(bs):
                weight=b*divide(bs[i:],e)[-1]/abs(W)
                for j,x in enumerate(polynomial(bs[i+1:])):
                    tail[j]+=weight*x
            assert [c/W for c in A[p:]]==tail
            M=sum(j*x for j,x in enumerate(tail))
            assert 0<=M<=a*(J-1)
            assert sum((p-i)*c for i,c in enumerate(A))/W==q-M
            for n in range(p+1,p+21):
                h=comb(n+p-1,2*p)
                r=[F(comb(n+p-1-j,2*p),h) if j<n-p else F(0) for j in range(len(Q))]
                R=sum(x*y for x,y in zip(r,Q))/sum(Q)
                assert 1-R<=a*F(2*p,n+p-1)
                c=F(p+k,n-k)
                T=sum(x*comb(n+d-2-i,d-1) for i,x in enumerate(A) if i<n)/(h*W)
                rem=T-R*J
                assert rem==c+1-R+sum((x-R)*y for x,y in zip(r,tail))
                assert c<=rem<=c+(1-R)*J
                cap=R*(q+a*J-M)/(F(1,2)+a)+rem
                assert cap*h*abs(W)<=n*goodman(p,k,n)/k
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    samples=[[], [F(5469,10000)], [F(1,4)]*2,[F(1,6)]*3,[F(1,20)]*10,
             [F(1,3),F(1,9),F(1,20)], [F(1,15)]*8]
    print("exact product transfers",sum(check(bs) for bs in samples))
