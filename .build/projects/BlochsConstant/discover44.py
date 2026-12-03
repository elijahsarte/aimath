from cover43 import *
from fast_dual41 import selected_row,point_lower
from rotate42 import rotated_rows
from discover24 import task
import numpy as np,pickle
from scipy.optimize import linprog

def solve(args):
 k,extra=args;t,v=k;u,p=j.triple(t,v);ks=np.arange(2,j.N+1);z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(j.R)**(ks+1)/(ks+1)*mom
 n=6*len(read('radial_dual17.json')['rows'])+12;A=[];B=[]
 for i in range(n+len(extra)):
  kind,z,eta,rhs=selected_row(i,u,extra);zz=complex(*map(float,z))
  if kind=='sample':c=complex(*map(float,eta))*zz**ks
  else:c=np.zeros(j.N-1,complex);c[0]=zz
  A.append(np.r_[c.real,-c.imag]);B.append(float(rhs))
 bounds=[(-float(j.coef_bound(k)),float(j.coef_bound(k))) for k in ks]*2
 best=None
 for scale in (10000,1000000):
  sol=linprog(scale*np.r_[obj.real,-obj.imag],A_ub=A,b_ub=B,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,'time_limit':8})
  if not sol.success:continue
  dual=[[i,str(Q(round(-w/scale*10**16),10**16))] for i,w in enumerate(sol.ineqlin.marginals) if w<0]
  rr={'t':str(t),'v':str(v),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'};val=point_lower(rr)
  if best is None or val>best[1]:best=rr,val
 return best

