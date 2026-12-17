"""OpenAI Codex. Exact Gaussian rational checks for analytic centroid perturbations."""
from fractions import Fraction as F
from math import comb
from polynomial_grid import add, mul
from mobius_complex_quartic import scale, norm_square

zero=(F(0),F(0))
one=(F(1),F(0))


def total(values):
    v=zero
    for z in values:
        v=add(v,z)
    return v


def product(x,y):
    out=[zero]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i+j]=add(out[i+j],mul(a,b))
    return out


def divide(Q,power,s):
    out=[]
    for i in range(s+1):
        v=scale(one,comb(power,i))
        for j in range(1,min(i,len(Q)-1)+1):
            v=add(v,scale(mul(Q[j],out[i-j]),(-1)**(j+1)))
        out.append(v)
    return out


def check(data):
    Q=[one]
    b=[F(0)]
    for x,y,m in data:
        assert x*x+y*y==m*m and m>=0
        Q.append((F(x,100),F(y,100)))
        b.append(F(m,100))
    B=sum(b)
    v=total(Q)
    der=total(scale(z,i) for i,z in enumerate(Q))
    u=(der[0]*v[0]+der[1]*v[1])/norm_square(v)
    assert 2*u>=B and 1/(1+2*u)+3*B<=2
    count=0
    for p in range(1,9):
        for k in range(1,p+1):
            s=p-k
            d=2*p+1
            W=(-1)**s*comb(2*p,s)
            x=F(s,p)
            q=F(p+k,2*p)
            P=[zero]*(k-1)+[scale(v,(-1)**j) for j,v in enumerate(divide(Q,d,s))]
            g=scale(total(scale(z,p-i) for i,z in enumerate(P)),F(1,W))
            assert g==scale(divide(Q,d-2,s)[-1],F(1,abs(W)))
            assert norm_square(g)<=(q/(1-B*x))**2
            A=product(P,Q)
            E=divide(Q,d-1,s)
            for n in range(p+1,p+13):
                h=comb(n+p-1,2*p)
                r=[F(comb(n+p-1-j,2*p),h) if j<n-p else F(0) for j in range(len(Q))]
                loss=sum(c*(1-f) for c,f in zip(b,r))
                R=total(scale(z,f) for z,f in zip(Q,r))
                T=total(scale(z,F(comb(n+p-1-j,2*p),h*W))
                        for i,z in enumerate(A) if (j:=i-p)<n-p)
                c=F(p+k,n-k)
                rem=add(T,scale(mul(R,total(P)),F(-1,W)))
                err=total(scale(mul(Q[l],E[s-i]),F((-1)**i,abs(W))*(r[l-1-i]-r[l-i]))
                          for l in range(1,len(Q)) for i in range(min(s+1,l)))
                assert rem==add(scale(one,c),err)
                assert norm_square(err)<=(loss/(1-B*x))**2
                assert ((1+B-loss)*(2-x)/(1+2*u)+loss)/(1-B*x)<=2
                assert c+2<=F(2*n*(n+p),n*n-k*k)
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    samples=[[(24,18,30)],[(30,0,30),(-3,4,5)],[(0,0,0)]*3+[(0,50,50)],
             [(0,0,0)]*7+[(48,-14,50)],[(10,0,10),(0,-10,10),(9,12,15)]]
    print("exact analytic transfers",sum(check(a) for a in samples))
