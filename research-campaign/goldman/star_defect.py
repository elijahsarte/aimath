"""OpenAI Codex. Exact signed interpolation and triangular fixed-defect checks."""
from fractions import Fraction as Q
from math import factorial as f, comb

def mu(i,p,m):
    return (Q(m,(m+i)*f(i))*Q(p-i,p)*Q(2*p+m,2*p+m-i)
            *Q(f(2*p),f(2*p-i)*(2*p)**i))

def check():
    finite=lim=0
    for p in [2,3,5,11,19,31,47,71]:
        d=min(16,p-1)
        for m in [1,2,3,7,12,21,39,80,137,300]:
            N=comb(2*p+m-1,m)
            w=[]
            for i in range(d+1):
                j=p-i
                raw=Q(2*j*f(2*p+m),f(p+j)*f(i)*f(m-1)*((p+m)**2-j*j))
                h=mu(i,p,m)
                assert h==raw/N/(2*p)**i
                assert 0<h<=Q(m,(m+i)*f(i))
                w.append((-1)**i*h)
            for k in range(d+1):
                # t_k=1 and symmetric positive Laurent partner if k>0.
                z=sum(w[i]*Q(comb(2*p+k-i-1,k-i),(2*p)**(k-i)) for i in range(k+1))
                exact=comb(2*p+m+k-1,m+k)
                if k and m>=k:exact+=comb(2*p+m-k-1,m-k)
                assert z==Q(exact,N*(2*p)**k)
                finite+=1
    for m in range(1,129):
        for k in range(25):
            coeff=lambda i:Q((-1)**i*m,(m+i)*f(i)*f(k-i))
            assert sum(coeff(i) for i in range(k+1))==Q(f(m),f(m+k))
            # Leading signed remainder is homogeneous at each Laurent mode.
            derivative=sum((m+i)*coeff(i) for i in range(k+1))
            assert derivative==m*(k==0)
            lim+=1
    print('symmetric signed identities',finite,'limit identities and derivatives',lim)

if __name__=='__main__':
    assert __debug__
    check()
