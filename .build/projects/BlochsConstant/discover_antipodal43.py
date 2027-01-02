"""Untrusted fine-grid cutting-plane discovery of a fourfold symmetric dual."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Q
import joint18 as j
from fast_dual41 import sample,point_lower
from cover40 import read
import json

def run():
 ks=np.arange(2,j.N+1,2);obj=float(j.R)**(ks+1)/(ks+1)
 old=read('antipodal41.json');base=[];n=6*len(read('radial_dual17.json')['rows'])+12
 rows=[];A=[];B=[];seen=set()
 def add(i,l,a,b,d,grid):
  # convert by reflection/conjugation to first quadrant
  if i<0:i,l=-i,-l
  if l<0:l,b=-l,-b
  r=(i,l,a,b,d,grid)
  if r in seen:return
  seen.add(r);z,e,rhs=sample(*r);zz=complex(*map(float,z));ee=complex(*map(float,e));rows.append(r);A.append((ee*zz**ks).real);B.append(float(rhs))
 for kind,z,eta,rhs in base:
  if kind!='sample':continue
  i,l=[int(x*j.GRID) for x in z];a,b=eta;from math import lcm
  d=lcm(a.denominator,b.denominator);add(i,l,int(a*d),int(b*d),d,j.GRID)
 for i,l,a,b,d,g in old['extra']:add(i,l,a,b,d,g)
 grid=1280
 points=set((i*4,l*4) for i in range(289) for l in range(289) if 0<i*i+l*l<=288**2)
 for i,l,a,b,d,g in old['extra']:
  x=abs(i)*4;y=abs(l)*4
  points.update((x+dx,y+dy) for dx in range(-8,9) for dy in range(-8,9) if x+dx>=0 and y+dy>=0 and 0<(x+dx)**2+(y+dy)**2<=1152**2)
 xy=np.array(sorted(points));zz=(xy[:,0]+1j*xy[:,1])/grid;rho=abs(zz);Z=zz[:,None]**ks
 caps=1/(1-rho*rho)+1.36*rho**(j.N+1)*((j.N+3)-(j.N+2)*rho)/(1-rho)**2
 bounds=[(-float(j.coef_bound(k)),float(j.coef_bound(k))) for k in ks]
 for it in range(15):
  sol=linprog(1000*obj,A_ub=A,b_ub=B,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,'time_limit':20})
  if not sol.success:print('failed',sol.message,flush=True);break
  extra=[];dual=[]
  for r,w in zip(rows,sol.ineqlin.marginals):
   if w>=0:continue
   i,l,a,b,d,gridr=r
   for sign,flip in [(1,1),(-1,1),(1,-1),(-1,-1)]:
    extra.append([sign*i,sign*flip*l,a,flip*b,d,gridr]);dual.append([n+len(extra)-1,str(Q(round(-w/4000*10**14),10**14))])
  rr={'t':'0','v':'0','extra':extra,'dual':dual,'witness':'0','halfwidth':'0'}; val=point_lower(rr);print(it,len(rows),float(j.R)+sol.fun/1000,float(val),flush=True)
  if val>point_lower(old):old=rr;json.dump(rr,open('antipodal43.json','w'),indent=2)
  f=1+Z@sol.x; viol=abs(f)-caps;ids=np.argsort(viol)[-160:];ids=ids[viol[ids]>1e-10]
  if not len(ids):break
  for ix in ids:
   angle=-np.angle(f[ix]);sgn=1
   if abs(angle)>np.pi/2:angle-=np.sign(angle)*np.pi;sgn=-1
   n0=int(round(np.tan(angle/2)*100000));m=100000;a=sgn*(m*m-n0*n0);b=sgn*2*m*n0;d=m*m+n0*n0
   i,l=map(int,xy[ix]);add(i,l,a,b,d,grid)
if __name__=='__main__':run()
