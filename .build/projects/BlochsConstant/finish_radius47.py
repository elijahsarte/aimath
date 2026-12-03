"""Finish the radius-.590 cover by symmetric redistribution; discovery only."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
from radius_cover47 import *
from replay_radius47 import sparse,lean_cells
from rebalance47 import solve
import pickle,json

def run():
 C,D,V,S,parents,children=pickle.load(open('radiusrefine47_discovery.pkl','rb'));raw={key(r):r for r in read('radius_refined47.json')}
 todo=sorted({k for v,c in S if v<T for k in corners(c) if k[0] and k[1]!=1});print('odd-only targets',len(todo),flush=True)
 with ProcessPoolExecutor(max_workers=4) as pool:
  for k,ans in zip(todo,pool.map(solve,todo)):
   if ans and ans[1]>V[k]:raw[k]=sparse(ans[0]);V[k]=ans[1];print('improved',tuple(map(str,k)),float(V[k]),flush=True)
 S=sorted((cell_lower(c,V),c) for c in C);print('min',[(float(v),tuple(map(str,c))) for v,c in S[:8]],flush=True)
 # Refine again if needed, using valid exact antipodal estimates and rebalanced duals.
 for cycle in range(2):
  bad=[c for v,c in S if v<T];print('remaining',len(bad),flush=True)
  if not bad:break
  trial=[]
  for c in bad:
   a,b,d,e=c
   if curvature(c,0)*(b-a)**2>=curvature(c,1)*(e-d)**2:m=(a+b)/2;cc=[(a,m,d,e),(m,b,d,e)]
   else:m=(d+e)/2;cc=[(a,b,d,m),(a,b,m,e)]
   trial.append((c,cc))
  todo=sorted({k for _,cc in trial for c in cc for k in corners(c) if k not in V})
  for k in todo:V[k]=analytic(k)
  with ProcessPoolExecutor(max_workers=4) as pool:
   for k,ans in zip(todo,pool.map(solve,todo)):
    if ans and ans[1]>V[k]:raw[k]=sparse(ans[0]);V[k]=ans[1]
  for p,cc in trial:
   if min(cell_lower(c,V) for c in cc)>cell_lower(p,V):
    C.remove(p);C.extend(cc)
    if p in children:children.remove(p)
    else:parents.append(p)
    children.extend(cc)
  S=sorted((cell_lower(c,V),c) for c in C)
 # Only promote a target that the entire exploratory partition clears.
 target=min(Q(4485489,10000000),Q((S[0][0]*10**9).__floor__(),10**9));print('target',float(target),'worst',float(S[0][0]),flush=True)
 assert target>Q('.44853825')
 good=[c for v,c in S if v>=target];bad=[c for v,c in S if v<target];keys={k for c in C for k in corners(c)}
 data={'radius':str(R),'target':str(target),'parents':[list(map(str,c)) for c in parents],'children':[list(map(str,c)) for c in children],'records':[sparse(r) for k,r in raw.items() if k in keys],'certified':[list(map(str,c)) for c in sorted(good)],'uncovered':[list(map(str,c)) for c in sorted(bad)]}
 json.dump(data,open('radius_cover47_candidate.json','w'),separators=(',',':'))
 print('cells',len(good),len(bad),'records',len(data['records']),'parents',len(parents),'children',len(children),flush=True)
if __name__=='__main__':run()
