"""Untrusted search over fixed radii; exact replay uses radius_dual47."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Q
from radius_dual47 import point_lower,sample
from cover46 import read,j
import json

def run():
 old=next(x['record'] for x in read('radius_frontier47.json') if Q(x['radius'])==Q('.590'));n=6*len(read('radial_dual17.json')['rows'])+12
 rows=[];A=[];B=[];seen=set();ks=np.arange(2,j.N+1,2)
 def add(i,l,a,b,d,grid):
  if i<0:i,l=-i,-l
  if l<0:l,b=-l,-b
  r=(i,l,a,b,d,grid)
  if r in seen:return
  seen.add(r);z,e,rhs=sample(*r);rows.append(r);A.append((complex(*map(float,e))*complex(*map(float,z))**ks).real);B.append(float(rhs))
 for r in old['extra']:add(*r)
 # fine local sampling about active rows, plus global coarse grid
 grid=20480;points={(i*256,l*256) for i in range(73) for l in range(73) if 0<i*i+l*l<=72**2}
 for i,l,a,b,d,g in old['extra']:
  x=round(abs(i)*grid/g);y=round(abs(l)*grid/g)
  points.update((x+dx,y+dy) for dx in range(-12,13,2) for dy in range(-12,13,2) if x+dx>=0 and y+dy>=0 and 0<(x+dx)**2+(y+dy)**2<=18432**2)
 xy=np.array(sorted(points));zz=(xy[:,0]+1j*xy[:,1])/grid;rho=abs(zz);Z=zz[:,None]**ks;caps=1/(1-rho*rho)+1.36*rho**(j.N+1)*((j.N+3)-(j.N+2)*rho)/(1-rho)**2
 bounds=[(-float(j.coef_bound(k)),float(j.coef_bound(k))) for k in ks]
 results=[]
 for R in map(Q,['.590','.5902','.5904','.5906','.5908','.591']):
  best=None;obj=float(R)**(ks+1)/(ks+1)
  for it in range(12):
   sol=linprog(1000*obj,A_ub=A,b_ub=B,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,'time_limit':4})
   if not sol.success:break
   extra=[];dual=[]
   for r,w in zip(rows,sol.ineqlin.marginals):
    if w>=0:continue
    i,l,a,b,d,g=r
    for s,f in [(1,1),(-1,1),(1,-1),(-1,-1)]:
     extra.append([s*i,s*f*l,a,f*b,d,g]);dual.append([n+len(extra)-1,str(Q(round(-w/4000*10**16),10**16))])
   rr={'t':'0','v':'0','extra':extra,'dual':dual,'witness':'0','halfwidth':'0'};val=point_lower(rr,R)
   if best is None or val>best[0]:best=(val,rr)
   f=1+Z@sol.x;viol=abs(f)-caps;ids=np.argsort(viol)[-100:];ids=ids[viol[ids]>1e-10]
   if not len(ids):break
   for ix in ids:
    angle=-np.angle(f[ix]);sgn=1
    if abs(angle)>np.pi/2:angle-=np.sign(angle)*np.pi;sgn=-1
    m=1000000;nn=round(np.tan(angle/2)*m);a=sgn*(m*m-nn*nn);b=sgn*2*m*nn;d=m*m+nn*nn;i,l=map(int,xy[ix]);add(i,l,a,b,d,grid)
  if best:
   print(str(R),float(best[0]),len(rows),flush=True);results.append({'radius':str(R),'lower':str(best[0]),'record':best[1]});json.dump(results,open('radius_frontier49_discovery.json','w'),indent=2)
if __name__=='__main__':run()
