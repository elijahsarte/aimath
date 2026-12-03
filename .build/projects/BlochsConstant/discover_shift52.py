from discover_conditional52 import *
from shifted52 import geometry,lower,GRID,TARGET

def work(i):
    u,z=geometry(i);u=complex(*map(float,u));z=complex(*map(float,z));obj=z**(ks+1)/(ks+1)*u.conjugate()
    scale=1000
    sol=linprog(scale*np.r_[obj.real,-obj.imag],A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':12})
    if not sol.success:raise RuntimeError(sol.message)
    w=-sol.ineqlin.marginals/scale;r={'i':i,'lambda':str(Q(round(w[-1]*10**16),10**16)),'dual':[[j,str(Q(round(x*10**16),10**16))] for j,x in enumerate(w[:-1]) if round(x*10**16)>0]}
    v=lower(r,rows);r['lower']=str(v);return r,float(v)
if __name__=='__main__':
 rs=[]
 with ProcessPoolExecutor(max_workers=4) as pool:
  for r,v in pool.map(work,range(4*GRID),chunksize=1):
   rs.append(r)
   if r['i']%16==0:print(r['i'],v,flush=True)
 Path('shifted_circle52.json').write_text(json.dumps({'threshold':str(THRESHOLD),'target':str(TARGET),'grid':GRID,'extra':rows,'records':rs},separators=(',',':')))
 print('min',min(float(Q(r['lower'])) for r in rs),flush=True)
