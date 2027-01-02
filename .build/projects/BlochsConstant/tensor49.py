"""Exact arithmetic regressions for annular support and radial Jacobian.
These supplement, not replace, the Lean change-of-variables proof.
"""
from fractions import Fraction as Q
from itertools import product

def check():
    support=zero=jacobian=core=0
    for delta,r in product(map(Q,['1/20','23/100','467/2000','1/2','1']),map(Q,['-1','0','1/40','1/20','23/100','467/2000','1/3','1/2','3/4','1','2'])):
        for theta in (-2,-1,0,1,2): # symbolic angle membership; -2,2 represent endpoints
            valid= r>0 and -2<theta<2
            value = (r/(max(delta*delta,r*r)) if r<1 and r*r>=delta*delta else Q(0)) if valid else Q(0)
            rhs = 1/r if delta<=r<1 and -2<theta<2 else Q(0)
            assert value==rhs;support+=1
            if rhs:jacobian+=1
            else:zero+=1
    for a,b in product(range(-5,6),repeat=2):
        # Complex multiplication by a+ib, evaluated at 1 and i.
        def mul(u,v): return (u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0])
        D1=mul((1,0),(a,b));Di=mul((0,1),(a,b));iDi=mul((0,1),Di)
        assert (D1[0]+iDi[0],D1[1]+iDi[1])==(0,0);core+=1
    # Rational log enclosures using log(1/delta) = 2 atanh((1-delta)/(1+delta)).
    logchecks=0
    for delta,upper in [(Q(23,100),Q(59,40)),(Q(467,2000),Q(73,50)),(Q(1),Q(0))]:
        x=(1-delta)/(1+delta);n=48
        lo=2*sum(x**(2*k+1)/Q(2*k+1) for k in range(n));hi=lo+2*x**(2*n+1)/(Q(2*n+1)*(1-x*x))
        assert 0<=lo<=hi<=upper;logchecks+=1
    return {'polar_support_checks':support,'zero_support_checks':zero,'jacobian_cancellation_checks':jacobian,'holomorphic_core_checks':core,'log_enclosure_checks':logchecks}
if __name__=='__main__':
    import json
    print(json.dumps(check(),sort_keys=True))
