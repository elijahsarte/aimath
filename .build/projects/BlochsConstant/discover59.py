"""Exploratory LP with three antipodal constraints; exact replay of all retained rows."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
from discover_radius47 import *
from replay_radius47 import sparse
from conditional_cover56 import lower,THRESHOLD
from scipy.optimize import linprog
from rotate42 import rotated_rows
from radius_dual47 import primitive_tail
from scipy.spatial import cKDTree

def solve(task):
 k,extra,idx=task;t,v=k;u,p=j.triple(t,v);extra=list(dict.fromkeys(tuple(r) for r in extra));ks=np.arange(2,j.N+1);atoms=np.array([complex(*map(float,a)) for a in u]);P=float(R)**(ks+1)/(ks+1)*atoms[:,None]**ks;obj=np.array(list(map(float,p)))@P
 A=[];B=[];indices=list(idx)+list(range(NBASE,NBASE+len(extra)))
 for i in indices:
  kind,z,eta,rhs=selected_row(i,u,extra);zz=complex(*map(float,z));c=complex(*map(float,eta))*zz**ks if kind=='sample' else np.r_[zz,np.zeros(len(ks)-1)]
  A.append(np.r_[c.real,-c.imag]);B.append(float(rhs))
 for a in P:
  c=-np.where(ks%2==0,a,0);A.append(np.r_[c.real,-c.imag]);B.append(float(R-THRESHOLD+primitive_tail(R)))
 bounds=[(-float(j.coef_bound(int(k))),float(j.coef_bound(int(k)))) for k in ks]*2;scale=10000
 sol=linprog(scale*np.r_[obj.real,-obj.imag],A_ub=A,b_ub=B,bounds=bounds,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':8})
 if not sol.success:return None
 w=-sol.ineqlin.marginals/scale
 r=sparse({'t':str(t),'v':str(v),'extra':extra,'dual':[[i,str(Q(round(x*10**16),10**16))] for i,x in zip(indices,w[:-3]) if round(x*10**16)>0],'witness':'0','halfwidth':'0','lambda':[str(Q(round(x*10**16),10**16)) for x in w[-3:]]})
 val=lower(r);return r,float(val),float(R)+sol.fun/scale

if __name__=='__main__':
 cells=read('frontier59.json');todo=sorted({k for v,c in cells for k in corners(tuple(map(Q,c))) if k[0] and k[1]!=1})
 old=old_records();
 for n in (47,48,49,50,51):
  data=read('radius_cover47_data.json' if n==47 else f'radius_delta{n}.json');old.update({key(r):r for r in data['records']})
 old.update({key(r):r for r in read('conditional_cover52_data.json')['records']});old.update({key(r):r for r in read('conditional54_data.json')});old.update({key(r):r for r in read('conditional56_data.json')});old.update({key(r):r for r in read('conditional57_data.json')});old.update({key(r):r for r in read('conditional58_data.json')});keys=list(old);tree=cKDTree(np.array([list(map(float,k)) for k in keys]));anti=next(x['record'] for x in read('radius_delta49.json')['frontier'] if Q(x['radius'])==R)
 def tasks():
  for k in todo:
   _,ids=tree.query(list(map(float,k)),k=32);ext=[];idx=set(range(NBASE-12,NBASE));
   for i in ids:
    r=old[keys[int(i)]]
    for a,w in r['dual']:
     if Q(w)>0:
      if a<NBASE:idx.add(a)
      else:ext.append(tuple(r['extra'][a-NBASE]))
   ext+=rotated_rows(k,anti)
   yield k,ext,sorted(idx)
 print('tasks',len(todo),flush=True);out=[]
 with ProcessPoolExecutor(max_workers=4) as pool:
  for k,r in zip(todo,pool.map(solve,tasks())):
   if r:
    print(tuple(map(str,k)),r[1:],flush=True);out.append(r[0]);json.dump(out,open('conditional59_candidates.json','w'),separators=(',',':'))
