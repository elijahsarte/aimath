"""Split Parseval budget between even projection and odd perturbation."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
from radial17 import R,upper_sqrt
from fast_dual19 import powers,D
from odd42 import odd_penalty
import joint18 as j
N=61
RHOS=tuple(Q(i,100) for i in (76,78,80,82,84,86,88,90))
@lru_cache(maxsize=16)
def weights(rho):
    q=(R/rho)**2
    cap=1/(1-rho**2)**2-1
    # Uniform moment modulus <= 1, with parity-specific geometric tails.
    even=R**2*(sum(q**k/Q(k+1)**2 for k in range(2,N,2))+q**(N+1)/(Q(N+2)**2*(1-q*q)))
    odd={k:R**2*q**k/Q(k+1)**2 for k in range(3,N,2)}
    tail=R**2*q**N/(Q(N+1)**2*(1-q*q))
    return cap,even,odd,tail
@lru_cache(maxsize=4096)
def moments(t,v):
    atoms,ws=j.triple(t,v);sums={k:[0,0] for k in range(3,N,2)}
    for z,w in zip(atoms,ws):
        for k,(x,y) in enumerate(powers(z),2):
            if k>=N:break
            if k in sums:
                sums[k][0]+=x*w.numerator//w.denominator
                sums[k][1]+=y*w.numerator//w.denominator
    return {k:min(Q(1),Q(isqrt(x*x+y*y)+1+2*k+6,D))**2 for k,(x,y) in sums.items()}
@lru_cache(maxsize=4096)
def lower(t,v,A):
    if t==0 or v==1:return A
    d=odd_penalty(t,v)
    if A+d>=R:return A-d
    ms=moments(t,v);best=d
    for rho in RHOS:
        cap,ev,odd,tail=weights(rho)
        S=sum(odd[k]*m for k,m in ms.items())+tail
        # E >= A; if E >= A+d, E+O>=A. Otherwise E <= A+d,
        # even coefficients consume at least (R-A-d)^2/ev.
        remaining=max(Q(0),cap-(R-A-d)**2/ev)
        best=min(best,upper_sqrt(S*remaining))
    return A-best
