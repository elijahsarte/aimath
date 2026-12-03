"""Optional floating-point discovery only: requires numpy and scipy. No global claim."""
import numpy as np
from scipy.optimize import linprog, differential_evolution
from numpy.polynomial.polynomial import polyval
N=28; k=np.arange(2,N+1,2)
rhos=np.linspace(.05,.8,16); angles=np.linspace(0,np.pi/2,41); phase=np.exp(-2j*np.pi*np.arange(32)/32)
z=(rhos[:,None]*np.exp(1j*angles)).ravel(); rr=np.abs(z); Z=z[:,None]**k
T=1.36*rr**(N+1)*((N+3)-(N+2)*rr)/(1-rr)**2
A=(Z[:,None,:]*phase[None,:,None]).real.reshape(-1,len(k)); b=(1/(1-rr**2)[:,None]+T[:,None]-phase.real).ravel()
r=.581522
res=linprog(r**(k+1)/(k+1),A_ub=A,b_ub=b,bounds=[(-1,-1)]+[(-1.36*(i+2),1.36*(i+2)) for i in k[1:]],method='highs')
print(res.success, r+res.fun,flush=True); print(res.x,flush=True)
p=np.zeros(N+2);p[1]=1;p[k+1]=res.x/(k+1)
# The exact certificate uses separately rounded, frozen coefficients.
th=np.exp(2j*np.pi*np.arange(256)/256)
def obj(v):
 x,y,s,cx,cy=v; a=x+1j*y; c=cx+1j*cy
 if abs(a)+s>=.97:return 10+abs(a)+s
 q=polyval(a+s*th,p)-c
 if np.abs(q).min()<.1:return 1
 w=np.angle(np.roll(q,-1)/q).sum()/(2*np.pi)
 return -np.abs(q).min() if abs(w-1)<.1 else 1
sol=differential_evolution(obj,[(-.65,.65),(-.65,.65),(.15,.95),(-.7,.7),(-.7,.7)],maxiter=65,popsize=12,seed=2026,polish=True)
print('candidate',sol.x,-sol.fun,flush=True)
