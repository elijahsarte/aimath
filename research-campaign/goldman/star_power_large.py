"""OpenAI Codex. Exact comparison transport and saddle ratio tests."""
from fractions import Fraction as Q
from math import comb, factorial
from star_power import exp_series


def transport(a,q):
    d=len(q)-1
    return [sum(q[i+j]*a[j] for j in range(d-i+1)) for i in range(d+1)]


def norm(q):
    return sum(abs(x)/factorial(i) for i,x in enumerate(q))


def check():
    entries=ratios=0
    for d in (1,2,4,8,12,16,24):
        n=4*d**3+2
        model=[Q(0)]+[Q(n,j*n**j) for j in range(1,d+1)]
        T=exp_series(model)
        for sign in (-1,1):
            gap=[Q(0)]+[Q(sign**j*(2*j+1),n**j) for j in range(1,d+1)]
            U=exp_series([x-y for x,y in zip(model,gap)])
            V=exp_series(gap)
            price=sum(d**j*abs(V[j]) for j in range(1,d+1))
            sharp=sum(factorial(d)//factorial(d-j)*abs(V[j]) for j in range(1,d+1))
            assert sharp<=price
            for i in range(d+1):
                e=[Q(int(i==k)) for k in range(d+1)]
                q=transport(U,e)
                assert transport(V,q)==transport(T,e)
                err=[x-y for x,y in zip(transport(V,e),e)]
                assert norm(err)<=sharp*norm(e)
                if i==d:
                    assert norm(err)==sharp*norm(e)
                for m in (1,d,n):
                    weighted=sum(abs(x)*m/(factorial(k)*(m+k)) for k,x in enumerate(err))
                    cost=sum(factorial(d)//factorial(d-j)*abs(V[j])*(m+d)/(m+d-j)
                             for j in range(1,d+1))
                    assert weighted<=cost*Q(m,factorial(i)*(m+i))
                    if i==d:
                        assert weighted==cost*Q(m,factorial(i)*(m+i))
                entries+=1
        for m in (1,d,2*d,n,10*n,100*n*n):
            v=Q(m,n+m)
            for k in range(1,d+1):
                up=down=Q(1)
                for j in range(k):
                    up*=Q(n+m+j,n*(m+j+1))
                    down*=Q(max(0,m-j),n*(n+m-j-1))
                assert up<=(1/(n*v))**k and down<=Q(1,n**k)
                if m<=2*d:
                    assert up==Q(comb(n+m+k-1,m+k),comb(n+m-1,m)*n**k)
                    assert down==(Q(comb(n+m-k-1,m-k),comb(n+m-1,m)*n**k) if k<=m else 0)
                ratios+=1
    print('transport columns',entries,'saddle pairs',ratios)


if __name__=='__main__':
    assert __debug__
    check()
