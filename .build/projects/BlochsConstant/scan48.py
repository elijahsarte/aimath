from replay_radius47 import *
import pickle
if __name__=='__main__':
 d=read('radius_cover47_data.json');x=replay(d['records'],d);pickle.dump(x,open('radius48_scan_discovery.pkl','wb'));print('weakest',[(float(v),tuple(map(str,c))) for v,c in x[-2][:40]],flush=True)
