from conditional52 import *
from radius_dual47 import base
from scipy.optimize import linprog
import numpy as np,json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
nbase=6*len(base())+12
# Reuse the exact antipodal sample directions, plus a coarse lattice of
# derivative disk half-planes. The solver may add constraints; replay checks all.
anti=next(x['record'] for x in read('radius_delta49.json')['frontier'] if Q(x['radius'])==R)
rows=sorted({tuple(x) for x in anti['extra']})
ks=np.arange(2,j.N+1)
u,_=j.triple(Q(0),Q(0))
A=[];b=[]
for i in range(nbase+len(rows)):
 kind,z,eta,rhs=selected_row(i,u,rows)
 if kind=='sample':c=complex(*map(float,eta))*complex(*map(float,z))**ks
 else:c=np.zeros(len(ks),complex);c[0]=complex(*map(float,z))
 A.append(np.r_[c.real,-c.imag]);b.append(float(rhs))
P=np.where(ks%2==0,float(R)**(ks+1)/(ks+1),0);A.append(np.r_[P,np.zeros(len(ks))]);b.append(float(THRESHOLD-R+primitive_tail(R)))
A=np.array(A);b=np.array(b);bounds=[(-float(j.coef_bound(int(k))),float(j.coef_bound(int(k)))) for k in ks]*2

def solve(task):
 k,imag,sign=task;obj=np.zeros(2*len(ks));obj[(k-2)+(len(ks) if imag else 0)]=-sign
 sol=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':10})
 if not sol.success:raise RuntimeError(sol.message)
 w=-sol.ineqlin.marginals
 r={'k':k,'imag':imag,'sign':sign,'lambda':str(Q(round(w[-1]*10**16),10**16)),'dual':[[i,str(Q(round(x*10**16),10**16))] for i,x in enumerate(w[:-1]) if round(x*10**16)>0]}
 v=upper(r,rows);r['upper']=str(v);return r,float(v),-sol.fun
if __name__=='__main__':
 tasks=[(k,i,s) for k in range(2,13) for i in (False,True) for s in (-1,1)];rs=[]
 with ProcessPoolExecutor(max_workers=4) as pool:
  for r,v,f in pool.map(solve,tasks,chunksize=1):
   print(r['k'],r['imag'],r['sign'],v,f,flush=True);rs.append(r)
 Path('conditional_coefficients52.json').write_text(json.dumps({'threshold':str(THRESHOLD),'extra':rows,'records':rs},indent=2))
