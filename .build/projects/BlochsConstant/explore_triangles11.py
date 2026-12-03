"""Optional numerical upper-bound family search; not interval certified.
Hyperbolic Coxeter triangles with angles pi/m_i and flat target angles 2*pi/m_i.
The reflection tiling has simple ramification at vertices. Uses mpmath/scipy.
"""
from fractions import Fraction as Q
import math,json
import numpy as np
from scipy.optimize import differential_evolution,minimize
from scipy.special import gamma,beta
import mpmath as mp
mp.mp.dps=25
def hyp2f1(a,b,c,z): return complex(mp.hyp2f1(a,b,c,complex(z)))

def triples():
    # sorted m>=3 with sum 1/m=1/2. For m1=2 no finite solution.
    out=[]
    for m in range(3,7):
        for n in range(m,100):
            r=Q(1,2)-Q(1,m)-Q(1,n)
            if r>0 and r.numerator==1 and r.denominator>=n:out.append((m,n,r.denominator))
    return out

def candidate(ms):
    al,be,ga=[1/m for m in ms]; a=(1-al-be-ga)/2; b=(1-al-be+ga)/2
    # Hyperbolic distance between vertices 0,1 and Gauss value at t=1.
    c=(math.cos(math.pi*ga)+math.cos(math.pi*al)*math.cos(math.pi*be))/(math.sin(math.pi*al)*math.sin(math.pi*be))
    q=gamma(1+al)/gamma(1-al)*gamma(1-al-a)*gamma(1-al-b)/(gamma(1-a)*gamma(1-b))
    K=math.sqrt((c-1)/(c+1))/q; R=1/(2*math.sin(2*math.pi*ga)); scale=1/(beta(2*al,2*be)*K*al)
    def fun(x):
        t=np.exp(x[0]+1j*x[1]); den=hyp2f1(a,b,1-al,t); num=hyp2f1(a+al,b+al,1+al,t)
        z=K*t**al*num/den
        N=(1-abs(z)**2)*scale*abs(t)**al*abs(1-t)**be*abs(den)**2
        return R/N if np.isfinite(N) and N>0 else 1000.
    result=differential_evolution(fun,[(-8,8),(.001,math.pi-.001)],seed=11,maxiter=28,popsize=7,tol=1e-7,polish=True)
    return {'angles_denominators':ms,'sampled_best_cap_ratio':float(result.fun),'log_radius':float(result.x[0]),'angle':float(result.x[1])}
if __name__=='__main__':
    for ms in triples():print(json.dumps(candidate(ms)),flush=True)
