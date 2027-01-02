from cover28 import *
from moment21 import *
from envelope22 import *
from search28 import solve,task,ProcessPoolExecutor
from math import isqrt
from adaptive_cover22 import atomic_write
from rotated28 import cell_lower
from adaptive_cover19 import split
import os
T=Q('.4485055')
def band(c):
 lo,hi=moment_bounds(c);s=Q(isqrt(max(0,lo.numerator*10**24//lo.denominator)),10**12);return qmin(E,P,C,CAP,s,Q(1))
def main():
 rs,_=frontier();rs+=read('joint_extension28.json')['records'];old={key(r):r for r in rs};p=ROOT/'probe29_records.json';new={key(r):r for r in json.loads(p.read_text())} if p.exists() else {};vals={};rs+=list(new.values());allr={**old,**new}
 mom,_,_=classify_moments(parse_cells(read('joint_extension21.json')['uncovered']));parents=[c for c in mom if band(c)<T];print('parents',len(parents),flush=True)
 def visit(c,n):
  if band(c)>=T:return [],[c],[]
  ks=corners(c)
  for k in ks:
   if k in allr and k not in vals:vals[k]=point_lower(allr[k])
  if all(k in vals for k in ks):
   if cell_lower(c,vals)>=T:return [c],[],[]
   if n>0 and min(vals[k] for k in ks)>=T:
    a=[];b=[];d=[]
    for z in split(c):x,y,w=visit(z,n-1);a+=x;b+=y;d+=w
    return a,b,d
  return [],[],[c]
 with ProcessPoolExecutor(max_workers=3) as ex:
  for i in range(4):
   acc=[];bandc=[];rem=[]
   for c in parents:a,b,d=visit(c,3);acc+=a;bandc+=b;rem+=d
   print('accepted',len(acc),'band',len(bandc),'remaining',len(rem),'new',len(new),flush=True)
   atomic_write(ROOT/'probe29_partition.json',{'cells':[list(map(str,c)) for c in acc],'band':[list(map(str,c)) for c in bandc],'uncovered':[list(map(str,c)) for c in rem]})
   ks=list(dict.fromkeys(k for c in rem for k in corners(c) if k not in allr))[:48]
   if not ks:break
   for r,val in ex.map(solve,[task(k,rs) for k in ks]):
    k=key(r);new[k]=r;allr[k]=r;vals[k]=val;rs.append(r);atomic_write(p,list(new.values()))
if __name__=='__main__':
 os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';main()
