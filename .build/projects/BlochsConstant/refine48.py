from moment_curvature48 import *
from replay_radius47 import sparse,read,key,ProcessPoolExecutor
from refine_radius47 import cut,NBASE,cKDTree,np,old_records
from rebalance47 import solve
import pickle,json
T=Q('.448551')
def score(x):
    c,p=x;v=old_lower(c,p);return max(v,cell_lower48(c,p)) if v<T else v
# pool once per targeted pass; only weak cells evaluated by expensive new curvature
if __name__=='__main__':
 C,D,slabs,ks,existing,new,V,S,caps=pickle.load(open('radius48_scan_discovery.pkl','rb'))
 data=read('radius_cover47_data.json');raw={key(r):r for r in data['records']};old=old_records();old.update(raw)
 weak=[c for v,c in S if v<T];print('weak',len(weak),flush=True)
 with ProcessPoolExecutor(max_workers=4) as pool:
  scores=list(pool.map(score,[(c,{k:V[k] for k in corners(c)}) for c in weak],chunksize=2))
 sm=dict(zip(weak,scores));S=sorted((sm.get(c,v),c) for v,c in S);print('curvature gains',sum(sm.get(c,v)>v for v,c in pickle.load(open('radius48_scan_discovery.pkl','rb'))[-2]),'remaining',sum(v<T for v,c in S),'lowest',[(float(v),tuple(map(str,c))) for v,c in S[:10]],flush=True)
 pickle.dump((C,D,V,S,raw),open('radius48_curve_discovery.pkl','wb'))
 # First optimize the nondegenerate interior bottleneck with cutting planes.
 todo=sorted({k for v,c in S if v<T for k in corners(c) if k[0]>Q('.03') and k[1]<Q('.98') and V[k]<Q('.4495')});print('interior',len(todo),flush=True)
 keys=list(old);tree=cKDTree(np.array([list(map(float,k)) for k in keys]))
 def tasks():
  for k in todo:
   _,ids=tree.query(list(map(float,k)),k=7);ext=[]
   for i in ids:
    r=old[keys[int(i)]];ext.extend(r['extra'][i-NBASE] for i,w in r['dual'] if i>=NBASE and Q(w)>0)
   yield k,ext,Q('.4495')
 with ProcessPoolExecutor(max_workers=4) as pool:
  for k,ans in zip(todo,pool.map(cut,tasks())):
   if ans and ans[1]>V[k]:raw[k]=ans[0];V[k]=ans[1];print('interior improved',tuple(map(str,k)),float(V[k]),flush=True)
 # Optimize boundary with odd-only redistributions
 todo=sorted({k for v,c in S if v<T for k in corners(c) if k[0] and k[1]!=1 and (k[0]<=Q('.03') or k[1]>=Q('.98')) and V[k]<T});print('boundary',len(todo),flush=True)
 with ProcessPoolExecutor(max_workers=4) as pool:
  for k,ans in zip(todo,pool.map(solve,todo)):
   if ans and ans[1]>V[k]:raw[k]=sparse(ans[0]);V[k]=ans[1];print('boundary improved',tuple(map(str,k)),float(V[k]),flush=True)
 def rescore():
  vals=[(old_lower(c,V),c) for c in C];weak=[c for v,c in vals if v<T]
  with ProcessPoolExecutor(max_workers=4) as pool:vs=list(pool.map(score,[(c,{k:V[k] for k in corners(c)}) for c in weak],chunksize=2))
  sm=dict(zip(weak,vs));return sorted((sm.get(c,v),c) for v,c in vals)
 S=rescore();print('after optimize',sum(v<T for v,c in S),[(float(v),tuple(map(str,c))) for v,c in S[:12]],flush=True)
 pickle.dump((C,D,V,S,raw),open('radius48_optim_discovery.pkl','wb'))
