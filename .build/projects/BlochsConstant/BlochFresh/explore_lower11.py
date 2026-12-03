import numpy as np
from scipy.optimize import linprog,differential_evolution
from numpy.polynomial.polynomial import polyval
N=12
r=np.r_[np.linspace(.005,.95,60),.96,.97,.98,.99,.995]; th=np.linspace(0,np.pi,181); w=(r[:,None]*np.exp(1j*th)).ravel(); cap=1/(1-np.abs(w)); Z=w[:,None]**np.arange(1,N+1); margin=0.001*np.abs(w)
r0=.59; obj=r0**(2*np.arange(1,N+1)+1)/(2*np.arange(1,N+1)+1)
A=[];b=[]
for phi in np.arange(12)*2*np.pi/12:
 e=np.exp(-1j*phi); A.append((Z*e).real[::8]); b.append((cap-margin-e.real)[::8])
for i in range(10):
 res=linprog(obj,A_ub=np.vstack(A),b_ub=np.concatenate(b),bounds=[(-.995,-.995)]+[(-20,20)]*(N-1),method='highs')
 assert res.success,res.message
 f=1+Z@res.x; v=np.abs(f)-cap+margin; idx=np.argsort(v)[-800:]; idx=idx[v[idx]>1e-9]
 print(i,r0+res.fun, v.max(),len(idx),flush=True)
 if not len(idx):break
 e=np.exp(-1j*np.angle(f[idx])); A.append((Z[idx]*e[:,None]).real);b.append(cap[idx]-margin[idx]-e.real)
print('coeff',np.round(res.x,8).tolist(),flush=True)
p=np.zeros(2*N+2);p[1]=1;p[3::2]=np.round(res.x,8)/(2*np.arange(1,N+1)+1)
angles=np.exp(2j*np.pi*np.arange(512)/512)
def fun(v):
 a=v[0]+1j*v[1];s=v[2];c=v[3]+1j*v[4]
 if abs(a)+s>=.99:return 1+abs(a)+s
 q=polyval(a+s*angles,p)-c
 if abs(np.angle(np.roll(q,-1)/q).sum()/(2*np.pi)-1)>.1:return 1
 return -abs(q).min()
sol=differential_evolution(fun,[(-.7,.7),(-.7,.7),(.1,.95),(-1,1),(-1,1)],maxiter=70,popsize=12,seed=11,polish=True)
print('disk',sol.x,-sol.fun,flush=True)
