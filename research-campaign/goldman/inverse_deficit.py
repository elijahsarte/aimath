"""Exact first-entry deficit tests for the Grunsky vector criterion."""
from math import isqrt,comb
from fractions import Fraction as Q
from coupled_norm import vec,catalan,dot
from lifting import D

def check():
    assert Q(6,5)*Q(11,10)*16*Q(3,2)*Q(100,99)**2<36
    assert Q(3,8)+Q(1,4*16**2)<Q(100,256)
    for m in range(16,201):
        v,w=vec(m),vec(m-2)
        N=catalan(2*m+1)
        assert dot(v,w)==catalan(2*m-1)
        S=sum(i*x*y for i,(x,y) in enumerate(zip(v[1:],w),2))
        assert (128*S)**2>=m*N*N
        assert 2*sum(v[i-1]*w[i-1] for i in range(1,isqrt(m//4)+1))<=dot(v,w)
    return 185

def refined():
    # Exact inclusion-exclusion at delta = 4/(m^2 floor(sqrt m)).
    count=0
    for m in range(2,51):
        den=m*m*isqrt(m)
        v=vec(m)
        R=[D(m,m-i,2) for i in range(1,m+1)]
        N=dot(R,R)
        def coeff(j,l):
            if l==0: return int(j==0)
            if j<l: return 0
            return l*comb(2*j,j-l)//j
        y=[sum(comb(i,k)*(-4)**k*den**(i-k)*coeff(m+1-2*k,i-k)
               for k in range(i+1))*den**(m+1-i) for i in range(1,m+2)]
        assert all(0<=a<=b*den**(m+1) for a,b in zip(y,v))
        assert dot(y,y)*catalan(2*m-1)*(N+1)<=den**(2*m+2)*catalan(2*m)**2*N,m
        count+=1
    return count

if __name__=='__main__':
    print(check(),'Dyck bounds and',refined(),'direct tests')
