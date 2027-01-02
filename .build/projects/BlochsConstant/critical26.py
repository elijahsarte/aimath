"""Exact arithmetic for the five variable-radius puncture cases."""
from fractions import Fraction as Q
import json
CASES = [(960, 577, 2, 0), (970, 651, 1, 2), (980, 690, 1, 3), (990, 650, 0, 4), (990, 805, 2, 3)]
TARGET=Q(448503,10**6)
def p(q):
    u=(1-q)/(1+q)
    return (1-u*u)*(1+u*u/3+u**4/5+u**6/7)
def check():
    assert __debug__
    out=[]
    for R,e,m,n in CASES:
        R,e=Q(R,1000),Q(e,1000)
        a,b=p(Q(577,1000)/R),p(e/R)
        assert 0<a<=b<=1 and e<R<=1
        v=min(Q(51,100)*R*a**i*b**j for i in range(m+1) for j in range(n+1))
        assert v>TARGET
        out.append(dict(radius=str(R),outer_floor=str(e),inner_max=m,outer_max=n,minimum=float(v)))
    return out
if __name__=='__main__': print(json.dumps(check(),indent=2))
