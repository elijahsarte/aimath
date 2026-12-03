"""Exact local odd-moment Parseval bound, including a geometric infinite tail."""
from fractions import Fraction as Q
from math import isqrt,ceil
from functools import lru_cache
import joint18 as j
from fast_dual19 import powers,triple_int,D
from radial17 import upper_sqrt
R=j.R
RHO=Q(21,25)
K=41
@lru_cache(maxsize=1)
def weights():
    return {k:R**(2*k+2)/(Q(k+1)**2*RHO**(2*k)) for k in range(3,K,2)}
@lru_cache(maxsize=8192)
def odd_penalty(t,v):
    atoms,ws=j.triple(t,v)
    # Each integer power pair approximates the true power with modulus error <=2k/D.
    # Each weighted coordinate floor costs at most 2/D per atom; sum weights=1.
    sums={k:[0,0] for k in weights()}
    for z,w in zip(atoms,ws):
        for k,(x,y) in enumerate(powers(z),2):
            if k>=K:break
            if k in sums:
                sums[k][0]+=x*w.numerator//w.denominator
                sums[k][1]+=y*w.numerator//w.denominator
    sq=Q(0)
    for k,(x,y) in sums.items():
        e=isqrt(x*x+y*y)+1+2*k+6
        # The exact moment modulus is also <=1.
        sq+=min(Q(1),Q(e,D))**2*weights()[k]
    ratio=(R/RHO)**2
    tail=R**2*ratio**K/(Q(K+1)**2*(1-ratio**2))
    return upper_sqrt((sq+tail)*(1/(1-RHO**2)**2-1))
