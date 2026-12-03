"""Discover joint duals using neighboring previously checked active sample rows."""
import json,os
from fractions import Fraction as Q
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import joint18 as j
from fast_dual21 import point_lower
from adaptive_cover19 import corners
from cover21 import classify_moments
from envelope22 import classify_new
from wide_cover19 import parse_cells,area
from curvature23 import cell_lower
ROOT=Path(__file__).resolve().parent
TARGET=Q(448503,10**6)

def load():
 old=json.loads((ROOT/'joint_canonical20.json').read_text());ext=json.loads((ROOT/'joint_extension21.json').read_text()); rec=old['records']+ext['records']; _,pending,_=classify_moments(parse_cells(ext['uncovered']));_,pending,_=classify_new(pending);return rec,pending

def solve(task):
 import numpy as np
 from scipy.optimize import linprog
 t,v,extra=task;u,p=j.triple(t,v);ks=np.arange(2,j.N+1);z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(j.R)**(ks+1)/(ks+1)*mom
 A=[];b=[]
 for kind,z,eta,rhs in j.row_data(t,v,extra):
  zz=complex(*map(float,z))
  if kind=='sample': c=complex(*map(float,eta))*zz**ks
  else:c=np.zeros(j.N-1,complex);c[0]=zz
  A.append(np.r_[c.real,-c.imag]);b.append(float(rhs))
 bounds=[(-float(j.coef_bound(k)),float(j.coef_bound(k))) for k in ks]*2
 sol=linprog(np.r_[obj.real,-obj.imag],A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 if not sol.success:raise RuntimeError(sol.message)
 dual=[[i,str(Q(round(-w*10**14),10**14))] for i,w in enumerate(sol.ineqlin.marginals) if w<0];rec={'t':str(t),'v':str(v),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'}; val=point_lower(rec)
 return rec,val

def task(k,records):
 t,v=k;n=6*len(json.loads((ROOT/'radial_dual17.json').read_text())['rows'])+12
 nearest=sorted(records,key=lambda r:(float(Q(r['t'])-t)**2+float(Q(r['v'])-v)**2))[:5]
 extra=list(dict.fromkeys(tuple(r['extra'][i-n]) for r in nearest for i,w in r['dual'] if i>=n and Q(w)>0))
 return t,v,extra

def frontier():
 records,pending=load(); ext=json.loads((ROOT/'joint_extension23.json').read_text()); accepted=set(parse_cells(ext['cells']));return records+ext['records'],[c for c in pending if c not in accepted]

def main():
 import argparse
 from adaptive_cover22 import atomic_write
 p=argparse.ArgumentParser();p.add_argument('--budget',type=int,default=100);p.add_argument('--workers',type=int,default=2);a=p.parse_args()
 records,pending=frontier();old={(Q(r['t']),Q(r['v'])):r for r in records};out=ROOT/'search24_results.json';new=json.loads(out.read_text()) if out.exists() else json.loads((ROOT/'joint_extension24.json').read_text())['records'] if (ROOT/'joint_extension24.json').exists() else [];vals={(Q(r['t']),Q(r['v'])):point_lower(r) for r in new};known=set(old)|set(vals)
 keys={k for c in pending for k in corners(c)};oldvals={k:point_lower(old[k]) for k in keys&set(old)};vals.update(oldvals)
 pending.sort(key=lambda c:(sum(k not in known for k in corners(c)),-area([c]),c));tasks=[];seen=set(known)
 for c in pending:
  for k in corners(c):
   if k not in seen:seen.add(k);tasks.append(k)
 with ProcessPoolExecutor(max_workers=a.workers) as pool:
  for rec,val in pool.map(solve,[task(k,records+new) for k in tasks[:a.budget]]):
   new.append(rec);vals[Q(rec['t']),Q(rec['v'])]=val;atomic_write(out,new)
   good=[c for c in pending if all(k in vals for k in corners(c)) and cell_lower(c,vals)>=TARGET]
   print(len(new),rec['t'],rec['v'],float(val),'cells',len(good),'area',float(area(good)),flush=True)
if __name__=='__main__':
 os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';main()
