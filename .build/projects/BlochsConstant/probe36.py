from cover35 import *
from search28 import solve,task,stronger
from adaptive_cover22 import atomic_write
from adaptive_cover19 import split
from rotated28 import cell_lower
from wide_cover19 import area
import os
T32=Q('.4485140')
def constant31():
 x=R*R
 return Q(32888,10000)/2*x*x+Q(119,75)*x*(2*x/(1-x)**3-2*x)
def main():
 g,h,l,r,s,n,a,b=prepare();rs,_=frontier();rs+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']+read('joint_refinement30.json')['records'];d31=read('joint_refinement31.json');rs+=d31['records']+read('joint_refinement32.json')['records'];old={key(z):z for z in rs};old.update({key(z):z for z in d31['replacements']});old.update({key(z):z for z in read('joint_refinement32.json')['replacements']});old.update({key(z):z for z in read('joint_refinement34.json')['records']+read('joint_refinement35.json')['records']});rs=list(old.values());new={};allr=dict(old);vals={};p=ROOT/'probe36_records.json'
 if p.exists():new={key(z):z for z in json.loads(p.read_text())};allr.update(new)
 def hi(c):return a-constant31()*(1-s_floor(c))
 def visit(c,depth):
  if hi(c)>=T32:return [],[c],[]
  ks=corners(c)
  for k in ks:
   if k not in vals and k in allr:vals[k]=point_lower(allr[k])
  if all(k in vals for k in ks):
   if cell_lower(c,vals)>=T32:return [c],[],[]
   if depth and min(vals[k] for k in ks)>=T32:
    aa=[];bb=[];dd=[]
    for cc in split(c):x,y,z=visit(cc,depth-1);aa+=x;bb+=y;dd+=z
    return aa,bb,dd
  return [],[],[c]
 keys=list({k for group in g for c in group for k in corners(c)})
 with ProcessPoolExecutor(max_workers=4) as ex:
  vals.update(zip(keys,ex.map(point_lower,(allr[k] for k in keys),chunksize=8)))
  parents=[];keep=[]
  for i,group in enumerate(g):
   fun=original if i<2 else curved if i<7 else rotated
   strong=[c for c in group if fun(c,vals)>=T32];weak=[c for c in group if c not in strong];keep.append(strong);parents+=weak
  parents+=h
  print('constant',float(constant31()),'weak parents',len(parents),'kept',sum(map(len,keep)),flush=True)
  tried=set()
  for it in range(8):
   aa=[];bb=[];dd=[]
   for c in parents:x,y,z=visit(c,4);aa+=x;bb+=y;dd+=z
   print('iter',it,'new',len(new),'lp',len(aa),'high',len(bb),'missing',len(dd),'area',float(area(dd)),flush=True)
   atomic_write(ROOT/'probe36_partition.json',{'keep':[[list(map(str,c)) for c in group] for group in keep],'parents':[list(map(str,c)) for c in parents],'cells':[list(map(str,c)) for c in aa],'band':[list(map(str,c)) for c in bb],'uncovered':[list(map(str,c)) for c in dd]})
   ks=list(dict.fromkeys(k for c in dd for k in corners(c) if k not in allr))[:32]
   if not ks:
    bad=list(dict.fromkeys(k for c in dd for k in corners(c) if k in vals and vals[k]<T32 and k not in tried))[:8]
    if not bad:break
    for rec,v in ex.map(stronger,bad):
     k=key(rec);tried.add(k)
     if v>vals[k]:new[k]=rec;allr[k]=rec;vals[k]=v;atomic_write(p,list(new.values()))
    continue
   for rec,v in ex.map(solve,[task(k,rs+list(new.values())) for k in ks]):
    k=key(rec);new[k]=rec;allr[k]=rec;vals[k]=v;atomic_write(p,list(new.values()))
if __name__=='__main__':os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';main()
