"""OpenAI Codex. Rational fourth-order endpoint controls."""
from fractions import Fraction as F
from itertools import product
from math import comb

def check(z,a,b,c):
    q=z/(1+z)
    A=-a*a*z*(1+z)/2
    P=(1+z)*(a+c*z)+b
    assert q*q*P*P/2==q*(z*(1+z)*(a+c*z)**2/2+b*z*(a+c*z))+q*q*b*b/2
    assert q*q*A*A/2==q*a**4*z**3*(1+z)/8
    assert -A*(a*z)**2/2-(a*z)**4/(8*q)==a**4*z**3*(1+z)/8
    return 1

def tail(p,k):
    a=[F(comb(2*p,p-k-j),comb(2*p,p-k)) if j<=p-k else F(0) for j in range(6)]
    assert a[4]<=F(p-k,p)*a[3]
    assert a[5]<=F(p-k,p)*a[4]
    assert (1-F(k,p)**2)**2<=16*a[1]**2
    return 1

if __name__=='__main__':
    assert __debug__
    print(sum(check(F(z,19),F(a,7),F(b,8),F(c,9))
              for z,a,b,c in product(range(1,20),range(-3,4),range(-2,3),range(-2,3))),
          sum(tail(p,k) for p in range(1,65) for k in range(1,p+1)))
