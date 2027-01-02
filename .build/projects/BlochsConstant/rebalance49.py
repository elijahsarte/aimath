from cover45 import *
from radius_cover47 import R
from radius_dual47 import point_lower
from fast_dual19 import triple_int
from scipy.optimize import linprog
import numpy as np,pickle
from concurrent.futures import ProcessPoolExecutor

def solve(k):
 anti=next(z['record'] for z in read('radius_frontier49_discovery.json') if Q(z['radius'])==R);u,p=j.triple(*k);n=6*len(read('radial_dual17.json')['rows'])+12
 weights={i-n:Q(w) for i,w in anti['dual']};W=[];extra=[]
 for atom,weight in zip(u,p):
  if not weight:continue
  x,y,d=triple_int(atom)
  for i in range(0,len(anti['extra']),2):
   a,b,e,f,g,grid=anti['extra'][i];rr=(x*a-y*b,y*a+x*b,e,f,g,grid*d);extra.extend([rr,(-rr[0],-rr[1],*rr[2:])]);W.append(weight*weights[i]);
 best=None
 for end in (19,25,31,35,45,55,65):
  ks=np.arange(3,end,2);A=[]
  for rr in extra[::2]:A.append(2*complex(rr[2],rr[3])/rr[4]*(complex(rr[0],rr[1])/rr[5])**ks)
  z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(R)**(ks+1)/(ks+1)*mom
  sc=1/max(1e-12,max(abs(obj)));m=len(W);nodd=2*len(ks);A=np.array(A).T;M=np.r_[A.real,A.imag];b=-sc*np.r_[obj.real,obj.imag];pen=np.array([float(j.coef_bound(int(k))) for k in ks]*2)
  lp=linprog(np.r_[np.zeros(m),pen],A_ub=np.block([[M,-np.eye(nodd)],[-M,-np.eye(nodd)]]),b_ub=np.r_[b,-b],bounds=[(-float(w)*sc,float(w)*sc) for w in W]+[(0,None)]*nodd,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':2})
  if not lp.success:continue
  dual=[]
  for i,(w,dx) in enumerate(zip(W,lp.x[:m])):
   dd=max(-w,min(w,Q(round(dx/sc*10**18),10**18)))
   for z,ww in ((2*i,w+dd),(2*i+1,w-dd)):
    if ww:dual.append([n+z,str(ww)])
  rec={'t':str(k[0]),'v':str(k[1]),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'};val=point_lower(rec,R)
  if best is None or val>best[1]:best=rec,val
 return best
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description='Untrusted odd-only multi-truncation dual discovery')
 parser.add_argument('t');parser.add_argument('v');args=parser.parse_args()
 result=solve((Q(args.t),Q(args.v)))
 if result is None:raise SystemExit('No dual found')
 print(json.dumps({'record':result[0],'exact_lower':str(result[1])},indent=2))
