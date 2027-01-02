from refine48 import *
from discover_radius47 import solve as sparse_solve,rotated_rows
from radius_cover47 import R
from replay_radius47 import parse_cells
if __name__=='__main__':
 C,D,V,S,raw=pickle.load(open('radius48_optim_discovery.pkl','rb'));k=(Q(9,32),Q(794993,800000));k2=(Q(9,32),Q(99999,100000));old=old_records();old.update(raw);keys=list(old);tree=cKDTree(np.array([list(map(float,k)) for k in keys]));anti=next(x['record'] for x in read('radius_frontier47.json') if Q(x['radius'])==R)
 tasks=[]
 for kk in (k,k2):
  _,ids=tree.query(list(map(float,kk)),k=10);ext=[];base=set(range(NBASE-12,NBASE))
  for i in ids:
   r=old[keys[int(i)]]
   for ii,w in r['dual']:
    if not Q(w):continue
    if ii>=NBASE:ext.append(tuple(r['extra'][ii-NBASE]))
    else:base.add(ii)
  ext.extend(rotated_rows(kk,anti));ext=list(dict.fromkeys(tuple(r) for r in ext));tasks.append((kk,ext,sorted(base)+list(range(NBASE,NBASE+len(ext))),True))
 with ProcessPoolExecutor(max_workers=2) as pool:
  for (kk,*_),ans in zip(tasks,pool.map(sparse_solve,tasks)):
   if ans and ans[1]>V[kk]:raw[kk]=sparse(ans[0]);V[kk]=ans[1]
   print('reopt',tuple(map(str,kk)),float(V[kk]),flush=True)
 if V[k]<Q('.4486'):
  ans=cut((k,tasks[0][1],Q('.4487')))
  if ans and ans[1]>V[k]:raw[k]=sparse(ans[0]);V[k]=ans[1]
  print('cut',float(V[k]),flush=True)
 vals=[(old_lower(c,V),c) for c in C];weak=[c for v,c in vals if v<T]
 with ProcessPoolExecutor(max_workers=4) as pool:vs=list(pool.map(score,[(c,{k:V[k] for k in corners(c)}) for c in weak],chunksize=2))
 sm=dict(zip(weak,vs));S=sorted((sm.get(c,v),c) for v,c in vals);print('final',[(float(v),tuple(map(str,c))) for v,c in S[:5]],flush=True)
 target=min(T,Q(floor(S[0][0]*10**9),10**9));d=read('radius_cover47_data.json');d['target']=str(target);d['records']=list(raw.values());json.dump(d,open('radius_cover48_discovery.json','w'),separators=(',',':'));print('target',str(target),flush=True)
