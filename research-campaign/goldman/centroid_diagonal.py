"""OpenAI Codex. Exact phase, pole and loss calculations at the upper edge."""
from fractions import Fraction as F
from math import comb
from centroid_analytic import add,scale,total,one,zero,mul,norm_square,divide,product
from centroid_poisson import sub


def check(p,n,Q):
    t=F(n,p)
    h=comb(n+p-1,2*p)
    P=[zero]*(p+1)
    inputs=[]
    for k in range(1,p+1):
        x=F(k,p)
        W=(F((k+p)%5-2),F(k%3-1))
        D=(-1)**(p-k)*comb(2*p,p-k)
        v=divide(Q,2*p+1,p-k)
        for j,y in enumerate(v):
            P[k-1+j]=add(P[k-1+j],scale(mul(W,y),F((-1)**j,D)))
        L=(1+x)/(t-x)
        J=1+(t+1)/(t+x)
        assert L+J==2*t*(t+1)/(t*t-x*x)
        inputs.append((W,L,J))
    P[p]=(F(-2,3),F(3,5))
    A=product(P,Q)
    T=total(scale(y,F(comb(n+p-1-j,2*p),h))
            for i,y in enumerate(A) if (j:=i-p)<n-p)
    R=sub(T,total(scale(w,L) for w,L,_ in inputs))
    direct=zero
    for k,(w,L,J) in enumerate(inputs,1):
        d=p-k
        D=comb(2*p,d)
        E=divide(Q,2*p,d)
        r=[F(comb(n+p-1-j,2*p),h) if j<n-p else F(0) for j in range(len(Q))]
        err=total(scale(mul(Q[l],E[d-i]),F((-1)**i,D)*(r[l-1-i]-r[l-i]))
                  for l in range(1,len(Q)) for i in range(min(d+1,l)))
        if n==p+1 and k==p:
            assert err==Q[1]
        direct=add(direct,mul(w,err))
    direct=add(direct,mul(total(P),total(scale(y,rj) for y,rj in zip(Q,r))))
    assert direct==R
    for omega in (one,(F(0),F(1)),(F(-3,5),F(4,5))):
        assert norm_square(omega)==1
        # Inputs use arbitrary positive envelope |Re W|+|Im W|.
        envelope=lambda w:abs(w[0])+abs(w[1])
        delta=sum(envelope(w)*(L+J) for w,L,J in inputs)-mul(omega,T)[0]
        assert delta==sum(envelope(w)*J+L*(envelope(w)-mul(omega,w)[0])
                          for w,L,J in inputs)-mul(omega,R)[0]
    return 1


if __name__=='__main__':
    assert __debug__
    count=0
    for c in (F(1,3),F(3,4),F(9,10)):
        Q=product([one,(0,c)],[one,(c,0)])
        for p in range(1,21):
            count+=sum(check(p,n,Q) for n in (p+1,p+2,2*p,5*p))
    for i in range(1,101):
        u=1+F(1,i)
        for j in range(1,51):
            a=F(j,7)
            # f(u)=(1+a)/(u+a) and x=1, with limiting loss 2/(1+a).
            assert 2*u*(u+1)/(u*u-1)*(1-(1+a)/(u+a))==2*u/(u+a)>2/(1+a)
            count+=1
    print('exact phase and diagonal controls',count)
