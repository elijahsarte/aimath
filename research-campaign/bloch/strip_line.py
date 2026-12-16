"""Exploratory floating-point prototype only. See strip_certs.py for the exact enclosure."""
from cmath import exp,pi
from math import comb,sqrt
n=exp(2j*pi/3);C=sqrt((5+3*sqrt(3))/2)
def Acoeff(N=130):
    I=sum(comb(2*j,j)/8**j*sum((-1)**k*comb(j,k)*(1/(3*k+1)+2/(6*k+1)) for k in range(j+1)) for j in range(22))/sqrt(2)
    B=I**3/4
    print(B)
    y=[0,-B]
    for i in range(N):
        y.append(6*sum(y[k]*y[i-k] for k in range(i+1))/((i+2)*(i+1)))
    # S(k)=3/8 y => k=P/Q, P'',Q''=−(3/16)y P,Q
    def sol(a,b):
        g=[a,b]
        for i in range(N):
            g.append(-3*sum(y[k]*g[i-k] for k in range(i+1))/(16*(i+2)*(i+1)))
        return g
    return sol(0,.47186165345268178),sol(1,0)
P,Q=Acoeff()
def tile(z,i,j,odd):
    u=abs(z)**2
    x=[p-z*q for p,q in zip(P,Q)]
    y=[q-z.conjugate()*p for p,q in zip(P,Q)]
    N=95
    D=[sum(x[k]*y[l-k] for k in range(l+1)) for l in range(N)]
    D=[sum(D[k]*D[l-k] for k in range(l+1)) for l in range(N)]
    T=[1/D[0]]
    for l in range(1,N):
        T.append(-sum(T[k]*D[l-k] for k in range(l))/D[0])
    a=n**i/2;b=n**j/2
    J=sum(t*(b**(l+1)-a**(l+1))/(l+1) for l,t in enumerate(T))
    return (-1)**odd*((b-a)*J).imag * P[1]**2*(1-u)**2 *sqrt(3)/(2*pi)
def step(T,i):
    z,s,o=T;m=n**i
    return (C*m*z.conjugate()-1)/(z.conjugate()-C*m.conjugate()),(s+2*i*(-1)**o)%3,1-o
def ctr(T):
    z,s,o=T
    # actual normal is (-1)^o * n^(s+i*(-1)^o)
    return ((1-s*(-1)**o)%3,(-1-s*(-1)**o)%3)
def strip(path):
    T=(0,0,0)
    for i in path:T=step(T,i)
    print(path,T,ctr(T))
    r=tile(T[0],*reversed(ctr(T)),T[2])
    for a in (0,1):
        V=T
        for l in range(14):
            V=step(V,ctr(V)[a])
            v=tile(V[0],*reversed(ctr(V)),V[2])
            r+=v
            if l<3: print(a,l,V,ctr(V),v)
        print(abs(V[0]),v)
    print(r)
if __name__=="__main__":
    strip([1,2])
    strip([2,0,2])
