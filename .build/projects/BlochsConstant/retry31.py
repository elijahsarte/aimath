from probe31 import *
from search28 import stronger
from concurrent.futures import ProcessPoolExecutor
if __name__=='__main__':
 p=read('probe31_partition.json');rs,_=frontier();rs+=read('joint_extension28.json')['records']+read('joint_refinement29.json')['records']+read('joint_refinement30.json')['records']+read('probe31_records.json');r={key(z):z for z in rs};ks={k for c in parse_cells(p['uncovered']) for k in corners(c) if point_lower(r[k])<T31};print('retry',ks,flush=True)
 with ProcessPoolExecutor(max_workers=2) as ex:
  rec=[]
  for z,v in ex.map(stronger,sorted(ks)):
   print(key(z),float(v),flush=True);rec.append(z);atomic_write(ROOT/'retry31_records.json',rec)
