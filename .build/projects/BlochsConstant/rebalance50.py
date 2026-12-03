"""Untrusted weighted least-squares odd residual minimization; exact replay is separate."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import lsq_linear
from replay_radius49 import *
from ellipsoid50 import point_lower50
from fast_dual19 import triple_int
import joint18 as j
from replay_radius47 import sparse

def solve50(k):
 anti=next(z['record'] for z in read('radius_delta49.json')['frontier'] if Q(z['radius'])==R);u,p=j.triple(*k);n=6*len(read('radial_dual17.json')['rows'])+12
 weights={i-n:Q(w) for i,w in anti['dual']};W=[];extra=[]
 for atom,weight in zip(u,p):
  if not weight:continue
  x,y,d=triple_int(atom)
  for i in range(0,len(anti['extra']),2):
   a,b,e,f,g,grid=anti['extra'][i];rr=(x*a-y*b,y*a+x*b,e,f,g,grid*d);extra.extend([rr,(-rr[0],-rr[1],*rr[2:])]);W.append(weight*weights[i]);
 best=None
 for end in (25,41,61):
  ks=np.arange(3,end,2);A=[]
  for rr in extra[::2]:A.append(2*complex(rr[2],rr[3])/rr[4]*(complex(rr[0],rr[1])/rr[5])**ks)
  z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(R)**(ks+1)/(ks+1)*mom
  sc=1/max(1e-14,max(abs(obj)));A=np.array(A).T;Wf=np.array(list(map(float,W)))
  for rho in (.8,.84,.9):
   # Work in relative pair weights, rescaled to [-1,1].
   pw=1/rho**ks;M=np.r_[(A*pw[:,None]).real,(A*pw[:,None]).imag]*Wf*sc;b=-sc*np.r_[(obj*pw).real,(obj*pw).imag]
   try:ans=lsq_linear(M,b,bounds=(-1,1),tol=1e-13,max_iter=120,lsmr_tol=1e-13)
   except ValueError:continue
   if not np.all(np.isfinite(ans.x)):continue
   dual=[]
   for i,(w,dx) in enumerate(zip(W,ans.x)):
    dd=w*max(Q(-1),min(Q(1),Q(round(float(dx)*10**14),10**14)))
    for z,ww in ((2*i,w+dd),(2*i+1,w-dd)):
     if ww:dual.append([n+z,str(ww)])
   rec=sparse({'t':str(k[0]),'v':str(k[1]),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'});val=point_lower50(rec,R)
   if best is None or val>best[1]:best=rec,val
 return best

if __name__=='__main__':
 import argparse,json
 parser=argparse.ArgumentParser(description='Untrusted bounded weighted least-squares dual search')
 parser.add_argument('t');parser.add_argument('v');args=parser.parse_args()
 result=solve50((Q(args.t),Q(args.v)))
 if result is None:raise SystemExit('No feasible dual record found')
 print(json.dumps({'record':result[0],'exact_lower':str(result[1])},indent=2))
