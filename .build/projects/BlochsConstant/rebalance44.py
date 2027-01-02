"""Untrusted odd-only redistribution of the rotated even certificate."""
from cover43 import *
from fast_dual41 import point_lower
from fast_dual19 import triple_int
import numpy as np
from scipy.optimize import linprog
import pickle

def solve(k):
 anti=read('antipodal43.json');u,p=j.triple(*k);ks=np.arange(3,j.N+1,2);pairs=[];W=[];A=[];extra=[];dual=[];n=6*len(read('radial_dual17.json')['rows'])+12
 weights={i-n:Q(w) for i,w in anti['dual']};assert len(weights)==len(anti['extra'])
 for atom,weight in zip(u,p):
  if not weight:continue
  x,y,d=triple_int(atom)
  for i in range(0,len(anti['extra']),2):
   a,b,e,f,g,grid=anti['extra'][i];a2,b2,e2,f2,g2,grid2=anti['extra'][i+1];assert (a2,b2,e2,f2,g2,grid2)==(-a,-b,e,f,g,grid) and weights[i]==weights[i+1]
   rr=(x*a-y*b,y*a+x*b,e,f,g,grid*d);extra.extend([rr,(-rr[0],-rr[1],*rr[2:])]);W.append(weight*weights[i]);z=complex(rr[0],rr[1])/rr[5];eta=complex(e,f)/g;A.append(2*eta*z**ks)
 z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(j.R)**(ks+1)/(ks+1)*mom
 # difference d in pair weights, scale by local odd target magnitude
 sc=1/max(1e-9,max(abs(obj)));m=len(W);nodd=2*len(ks);A=np.array(A).T;M=np.r_[A.real,A.imag];b=-sc*np.r_[obj.real,obj.imag];pen=np.array([float(j.coef_bound(int(k))) for k in ks]*2)
 # residual variables absolute value. Weight differences bounded by original pair weight.
 lp=linprog(np.r_[np.zeros(m),pen],A_ub=np.block([[M,-np.eye(nodd)],[-M,-np.eye(nodd)]]),b_ub=np.r_[b,-b],bounds=[(-float(w)*sc,float(w)*sc) for w in W]+[(0,None)]*nodd,method='highs',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,'time_limit':8})
 if not lp.success:return None
 for i,(w,dx) in enumerate(zip(W,lp.x[:m])):
  dd=max(-w,min(w,Q(round(dx/sc*10**18),10**18)))
  for z,ww in ((2*i,w+dd),(2*i+1,w-dd)):
   if ww:dual.append([n+z,str(ww)])
 rec={'t':str(k[0]),'v':str(k[1]),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'}
 return rec,point_lower(rec)
