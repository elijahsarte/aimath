from replay_radius47 import *
from moment_curvature48 import cell_lower48
import radius_cover47 as rc
import pickle
from functools import lru_cache
T=Q('.4485514')
newanti=next(x for x in read('radius_frontier49_discovery.json') if Q(x['radius'])==R)
@lru_cache(maxsize=1)
def anti49():return point_lower(newanti['record'],R)
rc.anti=anti49

def work(task):
    c,p=task;return cell_lower48(c,p)
if __name__=='__main__':
 d=read('radius_cover47_data.json');prev={key(r):r for r in d['records']};prev.update({key(r):r for r in read('radius_delta48.json')['records']}); C,D,sl,ks,ex,new,V,S,caps=replay(list(prev.values()),d)
 weak=[c for v,c in S if v<T];print('weak',len(weak),flush=True)
 with ProcessPoolExecutor(max_workers=4) as pool:vs=list(pool.map(work,[(c,{k:V[k] for k in corners(c)}) for c in weak],chunksize=2))
 sm=dict(zip(weak,vs));S=sorted((max(v,sm.get(c,v)),c) for v,c in S);print('weakest',[(float(v),tuple(map(str,c))) for v,c in S[:15]],flush=True);print('counts',[(float(t),sum(v<t for v,c in S)) for t in map(Q,['.4485511','.4485512','.4485513','.4485514','.4485515'])],flush=True)
 pickle.dump((C,D,V,S,prev),open('explore49.pkl','wb'))
