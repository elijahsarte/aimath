from cover41 import *
from fast_dual41 import selected_row,point_lower
from discover24 import task
import pickle, numpy as np
from scipy.optimize import linprog
import joint18 as j
T=Q('.448533')
def solve42(args):
 t,v,extra=args;u,p=j.triple(t,v);ks=np.arange(2,j.N+1);z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(j.R)**(ks+1)/(ks+1)*mom
 n=6*len(read('radial_dual17.json')['rows'])+12;A=[];B=[]
 for i in range(n+len(extra)):
  kind,z,eta,rhs=selected_row(i,u,extra);zz=complex(*map(float,z))
  if kind=='sample': c=complex(*map(float,eta))*zz**ks
  else:c=np.zeros(j.N-1,complex);c[0]=zz
  A.append(np.r_[c.real,-c.imag]);B.append(float(rhs))
 bounds=[(-float(j.coef_bound(k)),float(j.coef_bound(k))) for k in ks]*2
 sol=linprog(1000*np.r_[obj.real,-obj.imag],A_ub=A,b_ub=B,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':10})
 if not sol.success:return None
 dual=[[i,str(Q(round(-w/1000*10**14),10**14))] for i,w in enumerate(sol.ineqlin.marginals) if w<0];rr={'t':str(t),'v':str(v),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'};return rr,point_lower(rr)
if __name__=='__main__':
 G,H,L,R,S,sl,a,_=prepare();_,_,_,_,_,_,_,rec,vals,_=pickle.load(open('/mnt/data/rescan41.pkl','rb'));C=parseval_constant();rec.update({key(r):r for r in read('joint_refinement41.json')['records']});keys={k for g in G for c in g for k in corners(c)}
 for k in keys-set(vals):vals[k]=max(endpoint_lower(k,residual_lower41(rec[k]),a),a-C*(1-point_s(k))) if k in rec else a
 score=sorted(((original if i<2 else curved if i<7 else rotated)(c,vals),i,c) for i,g in enumerate(G) for c in g)
 weak=[(i,c) for v,i,c in score if v<T]; todo=sorted({k for i,c in weak for k in corners(c) if k in rec and vals[k]<Q('.44856')});anti=read('antipodal41.json');print('todo',len(todo),'anti rows',len(anti['extra']),flush=True)
 tasks=[];recs=list(rec.values())
 for k in todo:
  t,v,ext=task(k,recs);ext=list(dict.fromkeys(tuple(r) for r in list(ext)+anti['extra']));tasks.append((t,v,ext))
 improved=[]
 with ProcessPoolExecutor(max_workers=4) as pool:
  for rr in pool.map(solve42,tasks):
   if rr is None:continue
   r,v=rr;k=key(r)
   if v>vals[k]:
    print('improve',tuple(map(str,k)),float(vals[k]),float(v),flush=True);vals[k]=v;improved.append(r)
    json.dump(improved,open('fine42_records.json','w'))
 score=sorted(((original if i<2 else curved if i<7 else rotated)(c,vals),i,c) for i,g in enumerate(G) for c in g)
 print('counts',[(str(t),sum(v<t for v,i,c in score)) for t in map(Q,['.448526','.448528','.44853','.448532','.448533'])],flush=True)
 pickle.dump((G,H,L,R,S,sl,a,rec,vals,score),open('/mnt/data/fine42.pkl','wb'))
