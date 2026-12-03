"""Search affine moment minorants; floating point only for discovery."""
import json
from fractions import Fraction as Q
from pathlib import Path
import radial17 as r
import moment21 as m

def scan(ss, rounds=5):
 import numpy as np
 from scipy.optimize import linprog
 rows=list(dict.fromkeys(tuple(x[:5]) for file in ['radial_dual17.json','moment_dual21.json'] for x in json.loads((r.ROOT/file).read_text())['rows']))
 ks=np.arange(2,r.N+1); R=float(r.R); obj=R**(ks+1)/(ks+1); C=float(m.CAP)
 points=[(i,j) for i in range(-72,73) for j in range(73) if 0<i*i+j*j<=72**2]; z=np.array([complex(i,j)/r.GRID for i,j in points]);rho=abs(z); Z=z[:,None]**ks; caps=1/(1-rho*rho)+1.36*rho**(r.N+1)*((r.N+3)-(r.N+2)*rho)/(1-rho)**2
 idx={p:i for i,p in enumerate(points)}; A=[];b=[]
 for i,j,p,q,d in rows:
  e=complex(p,q)/d;k=idx[i,j];A.append((Z[k]*e).real);b.append(caps[k]-e.real)
 result=[]
 for s in ss:
  bounds=[(-s,-s),(-C*(1-s*s),-C*(1-s*s))]+[(-float(r.bound(k)),float(r.bound(k))) for k in ks[2:]]
  for it in range(rounds):
   sol=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method='highs')
   if not sol.success:print(s,'infeasible',sol.message,flush=True);break
   lam=-sol.ineqlin.marginals;v=obj+lam@np.array(A);e=R-lam@np.array(b)-sum(abs(v[i])*float(r.bound(k)) for i,k in enumerate(ks) if k>=4)
   if it==rounds-1 or R+sol.fun>.4495:
    du=[[*rows[i],str(Q(round(w*10**14),10**14))] for i,w in enumerate(lam) if w>0];print(s,R+sol.fun,e,v[:2],flush=True);result.append(dict(s=s,rows=du,e=e,p=v[0],c=v[1]));(r.ROOT/'affine_scan22_discovered.json').write_text(json.dumps(result));break
   f=1+Z@sol.x;viol=abs(f)-caps;ids=np.argsort(viol)[-300:];ids=ids[viol[ids]>1e-8]
   for k in ids:
    a=-np.angle(f[k]);sgn=1
    if abs(a)>np.pi/2:a-=np.sign(a)*np.pi;sgn=-1
    n=round(np.tan(a/2)*10000);M=10000;p=sgn*(M*M-n*n);q=sgn*2*M*n;d=M*M+n*n;e=complex(p,q)/d
    rows.append((*points[k],p,q,d));A.append((Z[k]*e).real);b.append(caps[k]-e.real)
 return result
if __name__=='__main__':scan([0,.05,.1,.15,.2,.3,.4,.5,.6,.7,.8,.9,.95,.98,1])
