import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Q
import json
from pathlib import Path
N=100; R=.588; D=80
points=[(i,j) for i in range(-72,73) for j in range(73) if 0<i*i+j*j<=72**2]
z=np.array([complex(i,j)/D for i,j in points]); rr=abs(z)
caps=1/(1-rr**2)+1.36*rr**(N+1)*((N+3)-(N+2)*rr)/(1-rr)**2
Z=z[:,None]**np.arange(2,N+1)
phases=[(1,0),(-1,0),(0,1),(0,-1),(3,4),(3,-4),(-3,4),(-3,-4),(4,3),(4,-3),(-4,3),(-4,-3)]
A=[];b=[]; keys=[]
for p,q in phases:
 e=complex(p,q)/abs(complex(p,q)); ix=np.arange(0,len(z),12); A.append((Z[ix]*e).real);b.append(caps[ix]-e.real);keys.extend((i,p,q,int(round(abs(complex(p,q))))) for i in ix)
obj=R**np.arange(3,N+2)/np.arange(3,N+2)
bounds=[(-1,-1),(0,0)]+[(-1.36*(k+2),1.36*(k+2)) for k in range(4,N+1)]
for it in range(8):
 M=np.vstack(A);rhs=np.concatenate(b)
 sol=linprog(obj,A_ub=M,b_ub=rhs,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 if not sol.success:print(sol.message);break
 lam=-sol.ineqlin.marginals;v=obj+lam@M; const=R-lam@rhs-sum(abs(v[k-2])*1.36*(k+2) for k in range(4,N+1));print(it,R+sol.fun,'exactfloat',const-v[0], 'slopes',v[:2],flush=True)
 out=[]
 for j,w in enumerate(lam):
  if w>0:
   i,p,q,d=keys[j];out.append([*points[i],p,q,d,str(Q(round(w*10**15),10**15))])
 json.dump({'degree':N,'grid':D,'radius':str(Q(str(R))),'rows':out},open(Path(__file__).resolve().parent/'radial_dual17_discovered.json','w'))
 f=1+Z@sol.x;viol=abs(f)-caps;idx=np.argsort(viol)[-600:];idx=idx[viol[idx]>1e-9]
 rows=[];right=[]
 for i in idx:
  a=-np.angle(f[i]);sgn=1
  if abs(a)>np.pi/2: a-=np.sign(a)*np.pi;sgn=-1
  n=round(np.tan(a/2)*10000);m=10000;p=sgn*(m*m-n*n);q=sgn*2*m*n;d=m*m+n*n;e=complex(p,q)/d
  rows.append((Z[i]*e).real);right.append(caps[i]-e.real);keys.append((int(i),p,q,d))
 if not rows:break
 A.append(np.array(rows));b.append(np.array(right))
