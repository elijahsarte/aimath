from explore49 import *
from rebalance49 import solve
from discover_radius47 import solve as sparse_solve,rotated_rows,NBASE,cKDTree,np
if __name__=='__main__':
 C,D,V,S,prev=pickle.load(open('explore49.pkl','rb'));old=old_records();old.update(prev)
 weak=[c for v,c in S if v<T];todo=sorted({k for c in weak for k in corners(c) if k[0] and k[1]!=1 and V[k]<Q('.448555')});print('todo',len(todo),flush=True)
 updates={}
 with ProcessPoolExecutor(max_workers=4) as pool:
  for k,ans in zip(todo,pool.map(solve,todo,chunksize=1)):
   if ans and ans[1]>V[k]:updates[k]=sparse(ans[0]);V[k]=ans[1];print('improved',tuple(map(str,k)),float(V[k]),flush=True)
 def scores():
  s=[(rc.cell_lower(c,V),c) for c in C];w=[c for v,c in s if v<T]
  from replay_radius48 import cell_score
  with ProcessPoolExecutor(max_workers=4) as pool:vs=list(pool.map(cell_score,[(c,{k:V[k] for k in corners(c)}) for c in w],chunksize=2))
  sm=dict(zip(w,vs));return sorted((max(v,sm.get(c,v)),c) for v,c in s)
 S=scores();print('weakest',[(float(v),tuple(map(str,c))) for v,c in S[:8]],flush=True);print('counts',[(float(t),sum(v<t for v,c in S)) for t in map(Q,['.4485511','.4485512','.4485513','.4485514','.4485515'])],flush=True)
 # save discovery independently of subsequent exact replay
 json.dump(list(updates.values()),open('delta49_discovery.json','w'),separators=(',',':'));pickle.dump((C,D,V,S,prev,updates),open('optimize49.pkl','wb'))
