from cover41 import *
from fine42 import solve42
from discover24 import task
from rotate42 import rotated_rows
from rotated28 import curvature
from odd42 import odd_penalty
import pickle
T=Q('.448535')
if __name__=='__main__':
 G,H,L,R,S,sl,a,rec,vals,score=pickle.load(open('/mnt/data/rotate42.pkl','rb'));C=parseval_constant();improved={key(r):r for r in read('rotated42_records.json')};rec.update(improved);anti=read('antipodal41.json');new={}
 def split(c):
  x,b,v,e=c
  if curvature(c,0)*(b-x)**2>=curvature(c,1)*(e-v)**2:
   m=(x+b)/2;return [(x,m,v,e),(m,b,v,e)]
  m=(v+e)/2;return [(x,b,v,m),(x,b,m,e)]
 parents=[(i,c) for v,i,c in score if v<T]; children={c:split(c) for i,c in parents}
 for it in range(2):
  missing=sorted({k for cc in children.values() for c in cc for k in corners(c)}-set(vals));todo=[]
  for k in missing:
   if k[0]==0 or k[1]==1:vals[k]=a
   elif k in rec:vals[k]=max(residual_lower41(rec[k]),a-C*(1-point_s(k)),a-odd_penalty(*k))
   else:todo.append(k)
  print('round',it,'new',len(todo),flush=True)
  tasks=[];recs=list(rec.values())
  for k in todo:
   t,v,ext=task(k,recs);ext=list(dict.fromkeys(tuple(r) for r in list(ext)+anti['extra']+rotated_rows(k,anti)));tasks.append((t,v,ext))
  with ProcessPoolExecutor(max_workers=4) as pool:
   for result,k in zip(pool.map(solve42,tasks),todo):
    vals[k]=max(a-C*(1-point_s(k)),a-odd_penalty(*k))
    if result:
     rr,v=result;new[k]=rr;vals[k]=max(v,vals[k]);print('new',tuple(map(str,k)),float(vals[k]),flush=True)
  results=[(min(rotated(c,vals) for c in children[p]),i,p) for i,p in parents]; print('results',[(float(v),i,tuple(map(str,p))) for v,i,p in results],flush=True)
  for t in map(Q,['.448535','.448534','.448533','.448532','.44853']):
   bad=[(i,c) for v,i,c in score if v<t]; ok=all(min(rotated(c,vals) for c in children[p])>=t for i,p in bad)
   if ok:
    ch=[c for i,p in bad for c in children[p]];ks={k for c in ch for k in corners(c)}
    assert all(k in rec or k in new or k[0]==0 or k[1]==1 for k in ks)
    json.dump({'target':str(t),'parents':[[i,list(map(str,c))] for i,c in bad],'children':[list(map(str,c)) for c in ch],'records':[r for k,r in new.items() if k in ks],'replacements':list(improved.values()),'uncovered':[]},open('final42.json','w'),indent=2);print('selected',str(t),len(bad),len(ch),flush=True);break
  if ok and t==T:break
  for v,i,p in results:
   if v<T:children[p]=[d for c in children[p] for d in (split(c) if rotated(c,vals)<T else [c])]
