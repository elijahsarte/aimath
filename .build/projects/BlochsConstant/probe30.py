from cover29 import *
from search28 import solve,task
from adaptive_cover22 import atomic_write
from adaptive_cover19 import split
from concurrent.futures import ProcessPoolExecutor
from search28 import frontier
from math import isqrt
from wide_cover19 import area
import os
T30=Q('.448510')
def all_records():
 rs,_=frontier();return rs+read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']
def odd_constant():
 # odd k=2m+1, |nu_k| <= m(m+1)(1-s); k=3 cap from Wikstrom.
 # 1.36*(k+2)/(k+1) <= 1.7 for k>=3.
 # sum m(m+1) x^m = 2x/(1-x)^3; R^(k+1)=R^2*x^m.
 from radial17 import R
 x=R*R
 return Q(17,10)*x*2*x/(1-x)**3

def main():
 rs=all_records();anti,val=solve(task((Q(0),Q(0)),rs));print('anti',float(val),'odd constant',float(odd_constant()),flush=True);atomic_write(ROOT/'anti30.json',anti)
 g,h,l,r,s,n=prepare(); vals={};old={key(r):r for r in rs};new={};allr=dict(old)
 p=ROOT/'probe30_records.json'
 if p.exists():new={key(r):r for r in json.loads(p.read_text())};allr.update(new)
 # Use rotated bounds everywhere, including previously certified old cells.
 from rotated28 import cell_lower
 def hi(c):return val-odd_constant()*(1-s_floor(c))
 def visit(c,depth):
  if hi(c)>=T30:return [],[c],[]
  ks=corners(c)
  for k in ks:
   if k not in vals and k in allr:vals[k]=point_lower(allr[k])
  if all(k in vals for k in ks):
   if cell_lower(c,vals)>=T30:return [c],[],[]
   if depth and min(vals[k] for k in ks)>=T30:
    a=[];b=[];d=[]
    for cc in split(c):x,y,z=visit(cc,depth-1);a+=x;b+=y;d+=z
    return a,b,d
  return [],[],[c]
 # precompute all existing corners parallel
 keys=list({k for group in g for c in group for k in corners(c)})
 with ProcessPoolExecutor(max_workers=4) as ex:
  vals.update(zip(keys,ex.map(point_lower,(allr[k] for k in keys),chunksize=8)))
  # Retain old groups where their actual certificate is sufficient; inspect weak ones.
  parents=[];keep=[]
  for i,group in enumerate(g):
   fun=original if i<2 else curved if i<7 else rotated
   strong=[c for c in group if fun(c,vals)>=T30];weak=[c for c in group if c not in strong];keep.append(strong);parents+=weak
  parents+=h
  print('weak parents',len(parents),'kept',sum(map(len,keep)),flush=True)
  for it in range(5):
   a=[];b=[];d=[]
   for c in parents:x,y,z=visit(c,4);a+=x;b+=y;d+=z
   print('iter',it,'new',len(new),'lp',len(a),'high',len(b),'missing',len(d),'area',float(area(d)),flush=True)
   atomic_write(ROOT/'probe30_partition.json',{'keep':[[list(map(str,c)) for c in group] for group in keep],'parents':[list(map(str,c)) for c in parents],'cells':[list(map(str,c)) for c in a],'band':[list(map(str,c)) for c in b],'uncovered':[list(map(str,c)) for c in d]})
   ks=list(dict.fromkeys(k for c in d for k in corners(c) if k not in allr))[:48]
   if not ks:break
   for rec,v in ex.map(solve,[task(k,rs+list(new.values())) for k in ks]):
    k=key(rec);new[k]=rec;allr[k]=rec;vals[k]=v;atomic_write(p,list(new.values()))
if __name__=='__main__':
 os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';main()
