from cover41 import *
from fine42 import solve42
from discover24 import task
from fast_dual19 import triple_int
from odd42 import odd_penalty
import pickle
T=Q('.448533')
def rotated_rows(k,anti):
 u,p=j.triple(*k);rows=[]
 for atom,w in zip(u,p):
  if not w:continue
  x,y,d=triple_int(atom)
  for i,l,a,b,e,grid in anti['extra']:
   rows.append((x*i-y*l,y*i+x*l,a,b,e,grid*d))
 return rows
if __name__=='__main__':
 G,H,L,R,S,sl,a,rec,vals,score=pickle.load(open('/mnt/data/odd42.pkl','rb'));C=parseval_constant();improved={key(r):r for r in read('fine42_records.json')};rec.update(improved);anti=read('antipodal41.json')
 todo=sorted({k for v,i,c in score if v<T for k in corners(c) if k in rec and vals[k]<Q('.44855')});print('rotated tasks',len(todo),flush=True)
 tasks=[];recs=list(rec.values())
 for k in todo:
  t,v,ext=task(k,recs);ext=list(dict.fromkeys(tuple(r) for r in list(ext)+anti['extra']+rotated_rows(k,anti)));tasks.append((t,v,ext))
 with ProcessPoolExecutor(max_workers=4) as pool:
  for result,k in zip(pool.map(solve42,tasks),todo):
   if result:
    rr,v=result
    if v>vals[k]:
     print('improve',tuple(map(str,k)),float(vals[k]),float(v),flush=True);vals[k]=v;improved[k]=rr
     json.dump(list(improved.values()),open('rotated42_records.json','w'))
 score=sorted(((original if i<2 else curved if i<7 else rotated)(c,vals),i,c) for i,g in enumerate(G) for c in g)
 print('counts',[(str(t),sum(v<t for v,i,c in score)) for t in map(Q,['.44853','.448532','.448533','.448535','.448536'])],flush=True)
 print('weakest',[(float(v),i,tuple(map(str,c))) for v,i,c in score[:10]],flush=True)
 pickle.dump((G,H,L,R,S,sl,a,rec,vals,score),open('/mnt/data/rotate42.pkl','wb'))
